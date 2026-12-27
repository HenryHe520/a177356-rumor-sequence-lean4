"""Cross-check two historical lengths, the true normalization, and TV."""
from math import sqrt
from fractions import Fraction as F
from collections import Counter
from itertools import product
from functools import lru_cache
import ctypes as ct
import numpy as np

from route import compile_local
from history_sample import I,ptr,sample

@lru_cache(None)
def values(s,j):
    Q=1<<j
    y=Counter(-sum(((x>>i)&1)*(s-i)*(1<<i) for i in range(j))%Q for x in range(Q))
    return tuple(y[r] for r in range(Q))

def finite():
    levels=ords=raw=signs=0
    for H in range(2,8):
        Q=1<<H
        k=H//2
        for s in range(Q):
            P=np.array([values(s%(1<<j),j)*(Q>>j) for j in range(H+1)],dtype=np.int64)
            R=np.diff(P,axis=0)
            assert np.array_equal(R@R.T,np.diag(np.diag(R@R.T)))
            ords+=H*(H-1)//2
            active=(P[k]>0)
            assert np.all(R[k:,~active]==0)
            # All choices of signs, each tested on its optimizing subset.
            for z in product([-1,1],repeat=H-k):
                d=np.array(z,dtype=np.int64)@R[k:]
                f=d>0
                assert int(2*d[f].sum())==int(np.abs(d).sum())
                denom=np.diag(R@R.T)[k:]
                assert sum(F(int(w)**2,int(c)) for w,c in zip(R[k:]@f,denom) if c)<=F(int(active.sum()),4)
                signs+=1
            # Exhaustive true rows of each phase. Common whole periods of outputs.
            n=s+4*Q
            J=((n-Q)//Q)*Q
            distributions=[]
            for j in range(k,H+1):
                z=np.arange(1,n-j+1,dtype=np.int64)
                for m in range(n-j+1,n+1):z=(2*z)%m
                counts=np.bincount(z,minlength=n+1)
                r=np.arange(1,J+1)
                assert np.array_equal(counts[r],P[j,r%Q])
                distributions.append(counts)
                raw+=len(z)
            U,V=distributions[0],distributions[-1]
            th=(P[k]*(P[H]==0)).sum()/Q
            err=1-J/(n-k)
            real=(U*(V==0)).sum()/(n-k)
            assert abs(th-real)<=err+1e-12
            tv=np.abs(U/(n-k)-V/(n-H)).sum()/2
            formal=np.abs(P[k]-P[H]).sum()/(2*Q)
            assert abs(tv-formal)<=2*err+1e-12
            levels+=1
    print("layer pairs, orthogonal pairs, signs, true starts",levels,ords,signs,raw,flush=True)

def short_run():
    seed=385132
    trials=1500000
    h=512
    rng=np.random.default_rng(seed)
    out=[]
    with compile_local('history_sample') as lib:
        lib.sample.argtypes=[I,I,I,ptr,ptr,ptr,ptr,I]
        lib.sample.restype=ct.c_int
        for i in range(0,trials,25000):
            size=(min(trials-i,25000),(h+63)//64)
            a=rng.bit_generator.random_raw(size)
            b=rng.bit_generator.random_raw(size)
            out.append(sample(lib,a,b,h))
    P=np.concatenate(out).astype(float)
    print("seed",seed,"formal pairs",trials,"each number is mean (standard error) / limit")
    def calc(x,expect):
        return "%.5f(%.5f)/%.5f"%(x.mean(),x.std(ddof=1)/sqrt(trials),expect)
    print("h k miss_later miss_distinct total_variation transform")
    for j in range(5,10):
        for offset in (1,2):
            H=1<<j;k=H>>offset
            a=k/H;d=1-a;x=P[:,j-offset];y=P[:,j]
            lam,mu=.7,1.3
            w=lam+mu/(1+d*mu)
            print(H,k,calc(x*(y==0),d**2),calc(k/4*((x>0)&(y==0)),d),
                  calc(abs(x-y)/2,sqrt(d/(d+4*a))),
                  calc(-H/4*np.expm1(-4*(lam*x+mu*y)/H),w/(1+a*w)))

if __name__=='__main__':
    finite()
    short_run()
