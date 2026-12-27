"""Exact independent tests for possible terminal layers of first meetings."""
from route import compile_local
import ctypes as ct
import sys
import numpy as np
from fractions import Fraction

I,U,J=ct.c_int64,ct.c_uint64,ct.c_int

def direct(H, early):
    checked=0
    for h in range(1,H+1):
        q = 1<<h
        x = np.arange(q,dtype=np.int64)
        w = sum(j*(x & (1<<j)) for j in range(h))
        for s in range(0,q,2):
            v=(s*x-w)&(q-1)
            a,b=[np.bincount(v[r::2],minlength=q) for r in (0,1)]
            assert (a@b==0) == bool(early(s//2,(h-1)//2))
            checked += 1
    return checked

def run(n):
    assert 1<=n<=15
    with compile_local("signed_first",("-march=native",)) as lib:
        f=lib.earliest
        f.argtypes=[I,J]; f.restype=J
        stats=lib.stats
        stats.argtypes=[J,ct.POINTER(U),ct.POINTER(U),U]
        stats.restype=None
        print("checked via both preimage counts",direct(13,f),flush=True)
        bound=12
        counts=(U*(n+1))()
        indices=(U*((n+1)*bound))()
        stats(n,counts,indices,bound)
        assert sum(counts)==4**n
        print("depth newly_forbidden still_possible possible_fraction_all_s first_examples")
        acc=1
        for j in range(1,n+1):
            new,rem=divmod(counts[j],4**(n-j))
            assert not rem
            acc=4*acc-new
            ex=list(indices[j*bound:j*bound+min(bound,new)])
            assert all(f(z//2,j)==2*j+1 for z in ex)
            print(2*j+1,new,acc,Fraction(acc,2*(4**j)),ex,flush=True)
        assert acc==counts[0]

if __name__=="__main__":
    run(int(sys.argv[1]))
