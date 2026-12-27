"""Checks for the one-time law on [S,S+2 floor(log_2 S)].
No part of the proof uses sampled data."""
from math import isqrt, floor
from random import Random
from check_rational_boundaries import compile_local, ct, U

def exact_grid():
    rng = Random(177356)
    checked = 0
    # A smaller version with tunable cutoff. Check the common fraction
    # directly by pairwise determinant and by the denominator rule.
    from fractions import Fraction
    for n in [18,23,31,43,61]:
        M=1<<n
        for S in [M,M+1,M+64,(5*M)//3,2*M-91]+[rng.randrange(M,2*M) for _ in range(30)]:
            B=30
            bound=12
            cutoff=2*n-17
            assert 8*B*bound**2*2**cutoff<S*S
            pairs={}
            for j in range(cutoff+1):
                for l in range(1,bound+1):
                    F=l<<j
                    k=(F+S//2)//S
                    if k and abs(F-S*k)<=B*k:
                        pairs[j,l]=Fraction(k,F)
            if pairs:
                R=next(iter(pairs.values()))
                assert all(x==R for x in pairs.values())
                assert set(pairs)=={(j,l) for j in range(cutoff+1) for l in range(1,bound+1)
                                if l%((1<<j)*R).denominator==0}
                checked+=len(pairs)
    print("Common fraction and denominator rule:",checked,"nonzero modes")
    # Direct dyadic jump positions against the digit formula.
    for h in range(2,12):
        d=1<<h
        for c,b in [(1,1),(157,11),(-54,17),(0,29)]:
            for v in range(1,d,2):
                def digit(x):
                    return sum(i*((x>>(h-i))&1)*(1<<(h-i)) for i in range(1,h+1))
                # Inputs at odd gridpoints of order h are continuous
                # in the truncated polygon of order h.
                assert c*v-b*digit(v)==c*(v-1)-b*digit(v-1)+c-b*h
                fine=lambda w: sum(i*((w>>(h+1-i))&1)*(1<<(h+1-i)) for i in range(1,h+2))
                assert (c*2*v-b*fine(2*v))-(c*(2*v-1)-b*fine(2*v-1)+c-b*(h+1))==2*b
    print("Jump positions and heights verified")

def walk(lib,n,S,limit):
    size=limit or S
    bins=(U*32)()
    cross=(U*4)()
    lib.at_layer(n,S,S,2,size,int(bool(limit)),1773562525,bins,cross)
    assert sum(cross)==size
    if n<=12:
        lo=hi=times=0
        for z in range(1,S+1):
            for m in range(S+1,S+2*n+1):
                b,zz=divmod(2*z-1,m)
                z=zz+1
                lo+=(b and z<=S//n)
                hi+=(not b and m+2-z<=S//n)
                times+=min(z,m+2-z)<=S//n
        assert (lo,hi,times)==tuple(bins[21:24])
    assert bins[20]==bins[21]+bins[22]
    print(n,S,size," ".join(f"{a/size:.7f}" for a in [*bins[20:25],cross[0]]),flush=True)

if __name__=="__main__":
    exact_grid()
    with compile_local("boundary_counts") as lib:
        lib.at_layer.argtypes=[ct.c_uint,U,U,ct.c_uint,U,ct.c_int,U,ct.POINTER(U),ct.POINTER(U)]
        lib.at_layer.restype=None
        print("Strict positive walk; n S size E_H E_low E_high E_visits E_H(H-1) Pr(no entries)")
        for n in [12,19,58]:
            M=1<<n
            for S in [M,isqrt(2*M*M),isqrt(3*M*M),M+(Random(177356+n).getrandbits(n)), (M+isqrt(5*M*M))//2, 2*M-1]:
                walk(lib,n,S,500000 if n==58 else 0)
