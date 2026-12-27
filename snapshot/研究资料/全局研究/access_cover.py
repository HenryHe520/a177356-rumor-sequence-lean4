"""An exact covering certificate, with separate bit-by-bit small-depth reference."""
import argparse
import ctypes as ct
from time import monotonic
from route import U,here,compile_local

def members(a,n):
    return [j for j in range(n) if (a[j//64]>>(j%64))&1]

def naive(h):
    R={0}
    for j in range(1,h+1):
        m=1<<j
        C={sum(i<<i for i in range(j) if x>>i&1)*pow(x,-1,m)%m for x in range(1,m,2)}
        R={d+i for d in R for i in (0,m//2) if (d+i+j+m//2)%m not in C}
    A={v for v in range(m) if all((v-j)%(1<<j)!=1<<(j-1) for j in range(1,h+1))}
    assert A=={(c-d)%m for c in C for d in R}
    return sorted(c//2 for c in C),sorted((d+1)%m//2 for d in R),sorted(v//2 for v in A)

def size(a):
    return sum(x.bit_count() for x in a)

def case(lib,h):
    assert 7<=h<=29
    n=1<<(h-1)
    array=U*(n//64)
    C,D,A=array(),array(),array()
    lib.prepare(h,C,D,A,(array*2)())
    if h<=13:assert tuple(members(a,n) for a in (C,D,A))==naive(h)
    initial=left=size(A)
    t=monotonic()
    chosen=[]
    prev=initial
    # Traverse residues by an odd increment. Keep only strictly useful ones.
    for i in range(n):
        d=(i*2654435761)&(n-1)
        if not (D[d//64]>>(d%64))&1:continue
        left=lib.take(h,C,A,d)
        if left<prev:chosen.append((2*d-1)%(2*n))
        if not left:break
        prev=left
        if i>1_000_000 or (i%64==0 and (here/"pause_replay.flag").exists()):break
    print("h C D A shifts missing scan_sec",h,size(C),size(D),initial,len(chosen),left,
          round(monotonic()-t,3),flush=True)
    assert not left and not size(A)
    return chosen

if __name__=="__main__":
    arg=argparse.ArgumentParser()
    arg.add_argument("--h",type=int,default=27)
    args=arg.parse_args()
    with compile_local("access_cover",("-march=native",)) as lib:
        V,I=ct.c_void_p,ct.c_uint32
        lib.prepare.argtypes=[I,V,V,V,V]
        lib.prepare.restype=None
        lib.take.argtypes=[I,V,V,I]
        lib.take.restype=I
        for h in [*range(7,14),17,21,23,25,args.h]:
            if (here/"pause_replay.flag").exists():break
            chosen=case(lib,h)
        else:print("shifts",chosen)
