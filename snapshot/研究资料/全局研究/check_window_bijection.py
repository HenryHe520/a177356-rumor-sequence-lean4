"""Full histograms (counts clipped at two) of the actual selected n bits."""
from route import compile_local
from ctypes import c_int,c_uint8,c_int64,POINTER
from collections import Counter
import numpy as np

def check(lib,n,b,ell,h=0,delta=0):
    L=n-b*ell-h
    assert 2<=ell<=L and h>=0 and n<=28
    counts=np.zeros(1<<n,dtype=np.uint8)
    stats=(c_int64*2)()
    assert lib.tally(n,b,ell,h,delta,counts.ctypes.data_as(POINTER(c_uint8)),stats)==0
    S,fail=stats
    n0,n1,n2=map(int,np.bincount(counts,minlength=3))
    assert n0+n1+n2==1<<n and n1+2*n2+fail<=S
    if n<=16:
        hist=Counter()
        for x in range(1,S+1):
            z=x
            ok=z>2
            word=''
            for m in range(S+1,S+L+b*n+h+1):
                q,z=divmod(2*z,m)
                ok &= z>2
                if any(S+L+i*n-(L if i==0 else ell)<m<=S+L+i*n+(h if i==b else 0) for i in range(b+1)):
                    word+=str(q)
            assert len(word)==n
            if ok:hist[int(word,2)]+=1
        assert S-sum(hist.values())==fail
        assert all(int(x)==min(hist[j],2) for j,x in enumerate(counts))
    print(n,b,L,ell,h,delta,S,fail,n0,n2,n1,f'{n1/S:.7f}',flush=True)
if __name__=='__main__':
    print('n b L l h delta S failure absent repeated unique unique_over_S')
    with compile_local("check_window_bijection") as lib:
        lib.tally.argtypes=[c_int]*5+[POINTER(c_uint8),POINTER(c_int64)]
        lib.tally.restype=c_int
        for n in [12,14,16,18,20,22,24]:
            check(lib,n,1,n//2)
        for n in [12,15,18,21,24]:
            check(lib,n,2,n//3)
        for n in [13,16,20,23]:
            check(lib,n,1,n//3,n//3,1)
