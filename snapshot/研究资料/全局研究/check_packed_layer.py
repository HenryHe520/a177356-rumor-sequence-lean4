"""All folded starts at T=2^(k+l+1)-k using a two-sided image and rank bitmaps."""
import ctypes as ct
import argparse
from time import monotonic
from route import compile_local, here
import check_fold_batches as fold
from check_extended_layer import Chunks, U, CENTERS, LAST

Id=ct.c_uint32
V=ct.c_void_p
class Packed(ct.Structure):
    _fields_=[(x,U) for x in ('n','lim','span','jump','nwords','length')]+[
        ('data',V),('rank',V),('packet',U*1024)]+[
            (x,U) for x in ('count','written','checked','work')]

def configure(dll):
    dll.mask_table.argtypes=[U,V,V,V]
    dll.mask_table.restype=U
    dll.product_jump.argtypes=[V,U,U,V,U,V,U]
    dll.product_jump.restype=ct.c_int
    dll.packed_jump.argtypes=[V,V,U,U,U,V,V,U]
    dll.packed_jump.restype=ct.c_int

def product(k,l):
    assert k>=2 and l>=2 and k+l<=40 and k%2==l%2==0
    v={0}
    u={0}
    for i in range(k):
        v|={(x+(i<<i))%(1<<k) for x in v}
    for j in range(l):
        u|={x+((l-j)<<j) for x in u}
    return k,l,(U*len(v))(*sorted(v)),(U*len(u))(*sorted(u))

class Table:
    def __init__(self,lib,n,h):
        assert 8<=h<=26 and not h%2
        self.n=n
        self.span=1<<(h-1)
        mask=(U*(self.span//64))()
        lib.initial(2*n,h,mask,type(mask)())
        self.rank=(Id*self.span)()
        self.pos=(Id*self.span)()
        self.length=lib.mask_table(h,mask,self.rank,self.pos)
        assert 1<=self.length<=self.span
        self.words=((1+(n+1)//2//self.span)*self.length+63)//64
        self.data=None

    def materialize(self):
        assert self.data is None
        if self.words*8>(1650<<20): raise MemoryError(self.words*8)
        self.data=(U*self.words)()

def best(lib,n,j,h):
    jj=sorted({max(1,j*(10+i)//10) for i in (-2,-1,0,1,2)})
    return min((Table(lib,n+a,h) for a in jj),key=lambda t:t.words)

def apply(lib,n,src,to=None,capacity=None):
    p=Packed(n=n)
    if to is not None:
        assert capacity is None and to.n>=n
        if isinstance(src,Table):assert src.words+to.words<=(2850<<17)
        to.materialize()
        p.span,p.jump,p.lim=to.span,to.n-n,(to.n+1)//2
        p.data,p.rank=ct.addressof(to.data),ct.addressof(to.rank)
        p.nwords,p.length=to.words,to.length
    if isinstance(src,Table):
        assert n==src.n
        out=None if to else (U*capacity)()
        code=lib.packed_jump(ct.byref(p),src.data,src.words,src.span,src.length,src.pos,
                             out,capacity or 0)
    else:
        k,l,v,u=src
        assert 2*n==(1<<(k+l+1))+l and to
        code=lib.product_jump(ct.byref(p),k,l,v,len(v),u,len(u))
    if code!=1: raise RuntimeError(code)
    if to is None:
        assert p.checked==capacity
        return out
    assert 1<=p.written<=p.checked<=(n+1)//2
    to.rank=None
    return p.written,p.checked

def check(lib):
    tests=0
    points=0
    for h in (8,10,12,16):
        for k in range(2,14,2):
            for l in range(2,19-k,2):
                if h>k+l:continue
                t=(1<<(k+l+1))-k
                raw=set(range(1,(t+2)//2+1))
                for s in range(t+1,t+k+l+1):raw=fold.short_step(s,raw)
                n=s//2
                a=Table(lib,n,h)
                c,r=apply(lib,n,product(k,l),a)
                assert r==c==len(raw)
                assert {2*y for y in apply(lib,n,a,capacity=c)}==raw
                for j in [1,7,31,73]:
                    b=best(lib,n,j,h)
                    d,r=apply(lib,n,a,b)
                    for m in range(2*n+1,2*b.n+1):raw=fold.short_step(m,raw)
                    assert r==c and d==len(raw)
                    assert {2*y for y in apply(lib,b.n,b,capacity=d)}==raw
                    tests+=1
                    points+=r
                    n,a,c=b.n,b,d
    print('passed',tests,points,flush=True)

def run(lib,k=20,l=16,h=20,cut=4_000_000,cap=1<<42):
    t=(1<<(k+l+1))-k
    assert 30<=k+l<=36 and 8<=h<=k+l and k+l<=t
    print('t k l h cut cap',t,k,l,h,cut,cap,flush=True)
    start=monotonic()
    src=product(k,l)
    print('two table sizes',len(src[-2]),len(src[-1]),flush=True)
    n=(t+k+l)//2
    work=0
    c=None
    while c is None or c>cut:
        to=best(lib,n,(2*n-t)//3,h)
        d,r=apply(lib,n,src,to)
        assert d>1 and (c is None or r==c)
        work+=r*(to.n-n)
        print('packed',2*to.n,d,r,to.words*8,work,round(monotonic()-start,2),flush=True)
        n,c,src=to.n,d,to
        del to
    a=apply(lib,n,src,capacity=c)
    del src
    while 2*n<cap:
        jump=min(cap//2-n,max(1,(2*n-t)//5))
        for boundary in (*CENTERS,LAST):
            if 2*n<boundary:jump=min(jump,boundary//2-n)
        b,d=fold.sparse(lib,n,jump,a,c)
        work+=c*jump
        print('list',2*(n+jump),d,c,work,round(monotonic()-start,2),
              list(b[:d]) if d<=20 else '',flush=True)
        if d==1:
            result=fold.resolve(lib,n,jump,a,c)
            break
        n,c,a=n+jump,d,b
    else:
        print('unsynced',2*n,c,flush=True)
        return
    m,y,pair,odd=result
    print('first common layer, distance, preceding half coordinates, odd predecessors',
          m,y,pair,odd,flush=True)
    lines=(here/'verify_route.log').read_text(encoding='utf-8-sig').splitlines()
    assert lines[-1]=='OK'
    events=[(int(z[0]),z[1]) for row in lines if (z:=row.split()) and z[0].isdigit()]
    assert (LAST,'Z') in events and all((v+2,'U') in events for v in CENTERS)
    base=max(k for k,s in events if k<=m)
    print('reference starts',base,flush=True)
    r=2
    while base<m:
        end=min(m,base+(1<<27))
        r=lib.replay(base,r,end)
        base=end
    assert r==y
    print('reference matched',m,y,'time',round(monotonic()-start,2),flush=True)
    return m,y

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--check',action='store_true')
    p.add_argument('--k',type=int,default=20)
    p.add_argument('--l',type=int,default=16)
    args=p.parse_args()
    with compile_local('fold_packed',('-march=native',)) as dll:
        configure(dll)
        lib=Chunks(dll)
        try:
            if args.check:check(lib)
            else: print('result',run(lib,args.k,args.l),flush=True)
        except InterruptedError:print('stopped by flag',flush=True)
