"""Recover both ordinary orientations from a single folded checkpoint."""
import argparse
import ctypes as ct
from time import monotonic
from random import Random
from pathlib import Path
from route import compile_local,here
from check_lifted_layer import load_list
from check_extended_layer import PAUSE
U=ct.c_uint64
Id=ct.c_uint32
V=ct.c_void_p
T=(1<<38)-20
def pred(lib,m,h,src,c,a,cap,table,head):
    assert m<(1<<44) and m-h>=3<<h and (m+2)<<h<1<<63 and 1<=h<=20
    return lib.parents(m,h,src,c,a,cap,table,head)

def run(lib,t,m,y,h=12,cap=2_000_000):
    assert t>=3<<h and 3<=y<=m-1 and 2*y!=m+2
    src=(U*cap)();a=(U*cap)()
    table=(Id*(6<<h))()
    head=(Id*(1<<h))()
    i=m;src[0]=y;c=peak=1;total=0
    start=monotonic()
    while i>t:
        if PAUSE.exists():raise InterruptedError()
        k=min(i-t,h)
        d=pred(lib,i,k,src,c,a,cap,table,head)
        if d>cap:raise MemoryError((i,c,d))
        peak=max(peak,d)
        total+=c
        i-=k
        c=d
        src,a=a,src
        if not c:break
    print("target",m,y,"reached",i,"count",c,"peak",peak,"expanded",total,
          "sec",round(monotonic()-start,3),flush=True)
    return src,c

def endpoints(t,m,V):
    for x in V:
        assert 3<=x<=t-1
        z=t+2-x
        r=x
        for i in range(t+1,m+1):
            r=2*r%i
            z=2*z%i
            assert 3<=r<i and 3<=z<i and r+z==i+2
        yield r,z

def configure(lib):
    lib.parents.argtypes=[U,Id,V,U,V,U,V,V]
    lib.parents.restype=U

def test(lib):
    rng=Random(232)
    cases=count=0
    table=(Id*(6<<12))();head=(Id*(1<<12))()
    for h in range(1,13):
        for extra in (0,2,3,101,1000):
            t=(3<<h)+extra;m=t+h
            tests=[3,4,5,(m+2)//2,(m+1)//2,m-1,m-2]
            tests+=[rng.randint(3,m-1) for i in range(20)]
            tests=sorted(set(tests))
            inverse={z:[] for z in tests}
            for x in range(3,t):
                r=x
                for i in range(t+1,m+1):
                    r=2*r%i
                    if not 3<=r<i:break
                else:
                    if r in inverse:inverse[r].append(x)
                count+=1
            src=(U*1)()
            a=(U*(t+2))()
            for y in tests:
                src[0]=y;c=pred(lib,m,h,src,1,a,t+2,table,head)
                assert sorted(a[:c])==inverse[y]
                cases+=1
    print("checked targets",cases,"forward starts",count,flush=True)

def certify(lib,checkpoint,index,h):
    n,c,X=load_list(checkpoint,T)
    m=2*n
    assert 0<=index<c
    y=2*X[index]
    print("T snapshot count index ordinary target",T,m,c,index,y,flush=True)
    a,d=run(lib,T,m,y,h)
    if d:
        roots=[a[i] for i in sorted({0,d//2,d-1})]
        for x,(u,v) in zip(roots,endpoints(T,m,roots)):
            assert u==y and v==m+2-y
            print("ordinary roots",x,T+2-x,"arrive",u,v,flush=True)
        print("OK",flush=True)
    else:print("no pair with the stronger avoidance condition",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--snapshot",type=Path)
    p.add_argument("--index",type=int,default=0)
    p.add_argument("--h",type=int,default=12)
    args=p.parse_args()
    with compile_local("reverse_witness",("-march=native",)) as lib:
        configure(lib)
        try:
            if args.snapshot:certify(lib,args.snapshot,args.index,args.h)
            else:test(lib)
        except InterruptedError:print("stopped by flag",flush=True)
