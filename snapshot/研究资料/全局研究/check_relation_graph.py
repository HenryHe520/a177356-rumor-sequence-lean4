"""Exact path-count certificate. Run from this directory under Windows."""
import ctypes as ct
from collections import Counter
from math import gcd
from route import compile_local

def reference(a,b,depth):
    c=a+b
    v={(p,k):1 for p in range(1,c) for k in range(1,c)}
    for _ in range(depth):
        u=dict.fromkeys(v,0)
        for (p,k),count in v.items():
            for d in (0,a,b,c):
                key=2*p-k,2*k-d
                if key in u:u[key]+=count
        v=u
        yield max(v.values())

def check(limit):
    lengths=Counter()
    missed=[]
    tests=0
    with compile_local("check_relation_graph") as lib:
        U=ct.c_uint64
        lib.certify.argtypes=[ct.c_int,ct.c_int,ct.POINTER(U),ct.POINTER(U)]
        lib.certify.restype=ct.c_int
        buf=(U*(2*limit*limit))()
        maxima=(U*60)()
        worst=0
        for c in range(3,limit+1):
            for a in range(1,(c+1)//2):
                b=c-a
                if gcd(a,b)>1:continue
                h=lib.certify(a,b,buf,maxima)
                assert h>=0
                depth=h or 60
                if c<=34 or h==0:
                    assert maxima[:depth]==list(reference(a,b,depth)),(a,b)
                    tests+=depth
                if h==0 and (a,b)!=(3,4):
                    for h,m in enumerate(reference(a,b,512),1):
                        if h%2==0 and m<1<<(h//2):
                            print("extended certificate",a,b,h,m,1<<(h//2))
                            lengths[h]+=1
                            break
                    else:missed.append((a,b))
                    continue
                if h==0:
                    missed.append((a,b))
                    continue
                assert h%2==0 and maxima[h-1]<1<<(h//2)
                lengths[h]+=1
                if h>worst:
                    worst=h
                    record=(a,b,h,maxima[h-1],1<<(h//2))
            if c%64==0:
                print("bound",c,"certified",lengths.total(),"remaining",missed[:20],flush=True)
    print("independent forward checks",tests)
    print("depths",sorted(lengths.items()))
    print("first example at largest C depth: a,b,h,max paths,threshold",record)
    print("excluded",lengths.total(),"exceptions",missed)
    assert missed==[(3,4)]

if __name__=='__main__':
    check(256)
