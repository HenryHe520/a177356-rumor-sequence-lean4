"""Compute and cross-check folded coalescence for entire layers."""
from route import compile_local
import ctypes as ct
import argparse
from collections import namedtuple
U=ct.c_uint32
W=ct.c_uint64
Record=namedtuple('Record','m size value at_two work left right prev when')
def config(lib):
    lib.sync.argtypes=[U,U,ct.c_void_p,ct.c_void_p,U,ct.c_void_p]
    lib.sync.restype=ct.c_int
    lib.replay.argtypes=[U,U,U]
    lib.replay.restype=U

def run(lib,t,cap,replay=True):
    assert 4<=t and t+2<=cap<=0xffffff00 and t%2==cap%2==0
    a=(U*(2*((t+4)//4)))()
    s=(ct.c_ubyte*(t+16))()
    out=(W*9)()
    status=lib.sync(t,cap,a,s,len(s),out)
    v=Record(*out)
    assert status==int(v.size>1),(status,v)
    if not status:
        assert v.m==v.when and v.at_two<=v.m-2 and v.prev==2 and v.left!=v.right
        if replay:
            p=lib.replay(t,v.left,v.m-1)
            q=lib.replay(t,v.right,v.m-1)
            assert p!=q and 2*(p+q)==v.m+2 and 2*min(p,q)==v.value
            assert lib.replay(0,1,v.m)==v.value
    return v

def simple(t,cap):
    a=set(range(1,(t+2)//2+1))
    for n in range(t+1,cap+1):
        a={min(2*x,n+2-2*x) for x in a}
        if len(a)==1:break
    return n,a

def check(lib):
    count=0
    for t in range(4,640,2):
        for cap in (t+2,t*2,16*t):
            v=run(lib,t,cap)
            n,s=simple(t,cap)
            assert v.m==n and v.size==len(s) and v.value in s
            count+=1
    print('small whole-layer tests',count,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--lo',type=int,default=3)
    p.add_argument('--hi',type=int,default=20)
    p.add_argument('--factor',type=int,default=64)
    p.add_argument('--check',action='store_true')
    args=p.parse_args()
    with compile_local('fold_sync',('-march=native',)) as lib:
        config(lib)
        if args.check:check(lib)
        print('t',*Record._fields,flush=True)
        for j in range(args.lo,args.hi+1):
            t=2**j
            print(t,*run(lib,t,min(args.factor*t,0xffffff00)),flush=True)
