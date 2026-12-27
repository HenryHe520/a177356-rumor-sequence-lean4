"""A larger all-layer test. Stop between C chunks if pause_replay.flag appears."""
import ctypes as ct
import argparse
from time import monotonic
import check_fold_batches as fold
from route import compile_local, here

U=ct.c_uint64
PAUSE=here/'pause_replay.flag'
POLL=ct.CFUNCTYPE(ct.c_int)
CENTERS=(129465909326,212089391806)
LAST=353617531486

class Chunks:
    def __init__(self,dll):
        fold.config(dll)
        self.dll=dll
        self.interrupted=False
        self.cb=POLL(self.poll)
        dll.set_check.argtypes=[POLL]
        dll.set_check.restype=None
        dll.set_check(self.cb)
        for function in ('dense','sparse'):
            f=getattr(dll,function+'_chunks')
            f.argtypes=getattr(dll,function).argtypes
            f.restype=U
    def poll(self):
        if PAUSE.exists():self.interrupted=True
        return int(self.interrupted)
    def __getattr__(self,name):
        f=getattr(self.dll,name+'_chunks' if name in ('dense','sparse') else name)
        def call(*args):
            if self.poll():raise InterruptedError()
            result=f(*args)
            if self.interrupted:raise InterruptedError()
            return result
        return call

def run(lib,t,cap,h=30,cut=2_000_000):
    assert 4<=t<=1<<35 and t%2==0 and h==30
    assert t+h+2<cap<=CENTERS[-1] and cap%2==0
    print('t cap h cut',t,cap,h,cut,flush=True)
    origin=monotonic()
    a=(U*(1<<(h-7)))()
    lib.initial(t+h,h,a,type(a)())
    n=(t+h)//2
    work=0
    c=None
    while 2*n<cap:
        jump=min(cap//2-n,max(4,(2*n-t)//4))
        to=(U*(1+(n+jump+1)//128))()
        used=U()
        d=lib.dense(n,jump,len(a),a,to,ct.byref(used))
        r=used.value
        assert 1<=d<=r<=(n+1)//2 and (c is None or r==c)
        work+=r*jump
        print('mask',2*(n+jump),d,r,work,round(monotonic()-origin,2),flush=True)
        if d==1:
            assert c and c>1
            result=fold.resolve(lib,n,jump,fold.unpack(lib,a,c),c)
            break
        n,c,a=n+jump,d,to
        del to
        if c<=cut:
            a=fold.unpack(lib,a,c)
            while 2*n<cap:
                jump=min(cap//2-n,max(1,(2*n-t)//5))
                b,d=fold.sparse(lib,n,jump,a,c)
                work+=c*jump
                print('list',2*(n+jump),d,c,work,round(monotonic()-origin,2),flush=True)
                if d==1:
                    result=fold.resolve(lib,n,jump,a,c)
                    break
                a,c,n=b,d,n+jump
            else:return None
            break
    else:return None
    m,y,pair,odd=result
    print('first common layer, distance, preceding half coordinates, odd predecessors',
          m,y,pair,odd,flush=True)
    # Check against the known reference from its closest earlier event, in chunks.
    lines=(here/'verify_route.log').read_text(encoding='utf-8-sig').splitlines()
    assert lines[-1]=='OK'
    events=[(int(z[0]),z[1]) for row in lines if (z:=row.split()) and z[0].isdigit()]
    assert (LAST,'Z') in events and all((v+2,'U') in events for v in CENTERS)
    start=max(k for k,s in events if k<=m)
    r=2
    print('reference start',start,'distance',r,flush=True)
    while start<m:
        end=min(m,start+(1<<27))
        r=lib.replay(start,r,end)
        start=end
    assert r==y
    print('reference matched, next center',min(z for z in CENTERS if z>=m),
          'seconds',round(monotonic()-origin,2),flush=True)
    return m,y

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--layer',type=int,default=1<<35)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    with compile_local('fold_chunks',('-march=native',)) as dll:
        lib=Chunks(dll)
        try:
            if args.check:fold.check(lib)
            else:
                result=run(lib,args.layer,CENTERS[-1])
                print('result',result,flush=True)
        except InterruptedError:print('stopped by flag',flush=True)
