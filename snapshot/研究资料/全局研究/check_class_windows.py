"""Predictable normalizers, endpoint labels, and dyadic starting residues."""
from math import ceil
from random import Random
from collections import Counter
from check_switches import words
import numpy as np
rng=Random(289)
stats=Counter()
W=[np.array(words(h)) for h in range(14)]

def power(s,j):
    x=np.arange(1<<j)
    return s*x-W[j]

def uniform_test(s,H,D,E):
    n=1<<(H+E)
    g=D+E
    k=max(D+1,H//3)
    v=np.arange(n)
    P=[]
    for i in range(H+1):
        M=1<<i
        P.append(np.bincount(power(s,i)%M,minlength=M)[v%M])
    F=np.array([rng.randrange(2) for _ in range(n)])
    G=[]
    adj=[]
    for j in range(k,H+1):
        a=rng.randint(0,E)
        c=rng.randrange(1<<a)
        l=rng.randrange(1<<D)
        r=rng.randint(l+1,1<<D)
        Q=1<<(j+a)
        prefix=np.arange(1<<j)>>(j-D)
        cond=(prefix>=l)&(prefix<r)
        U=np.bincount(power(s,j)[cond]%Q,minlength=Q)[(v+(c<<j))%Q]
        R=U-P[j]*((r-l)/2**(D+a))
        p=1<<(j-D)
        assert np.all(R.reshape(-1,p).sum(axis=0)==0)
        # Choose the sign after looking at all terminal labels.
        delta=P[j]-P[j-1]
        Z=R*(1 if (R*F).sum()>=0 else -1)+delta*(1 if (delta*F).sum()>=0 else -1)
        G.append(Z)
        adj.append(P[j-D])
        stats['projections']+=1
    A=np.cumsum(adj,axis=0).astype(float)
    B=A.copy()
    B[B==0]=1.
    total=np.array(G).sum(axis=0)
    rhs=0
    for l in range(g):
        S=np.zeros(n)
        for i in range(l,len(G),g):
            assert abs((S*G[i]/B[i]).sum())<1e-7
            S+=G[i]
            rhs+=np.sum(G[i]**2/B[i])
            stats['weighted terms']+=1
    assert (total**2/B[-1]).sum()<=rhs*g+1e-7
    assert np.sum(total*F)**2<=np.sum(A[-1]*F)*rhs*g+1e-6
    stats['windows']+=1

def physical(s,H):
    B=np.array([int((y%7<3)^(y%11==0)) for y in range(s)])
    y=np.arange(s)
    F=B.copy()
    for j in range(1,H+1):
        t=s-j
        F=F[(2*np.arange(t))%(t+1)]
        assert len(F)==t
        a=rng.randint(0,2); c=rng.randrange(1<<a)
        D=rng.randint(1,min(4,j))
        l=rng.randrange(1<<D);r=rng.randint(l+1,1<<D)
        z=np.arange(t)
        X=np.zeros(t,dtype=np.int64)
        for i in range(t+1,s+1):
            b,z=np.divmod(2*z,i)
            X=2*X+b
        assert np.all(F==B[z])
        prefix=X>>(j-D)
        valid=((np.arange(t)%(1<<a))==c)&(prefix>=l)&(prefix<r)
        actual=np.bincount(z[valid],minlength=s)
        Q=1<<(j+a)
        U=power(s,j)[(l<<(j-D)):(r<<(j-D))]
        formal=np.bincount(U%Q,minlength=Q)[(-y+(c<<j))%Q]
        assert np.all(actual<=formal)
        assert (actual!=formal).sum()<=2*j
        stats['rows']+=1
        stats['points']+=t

if __name__=='__main__':
    for H in range(4,11):
        for rep in range(80):
            uniform_test(rng.randrange(1<<(H+2)),H,rng.randint(1,min(H-1,3)),2)
        for rep in range(10):
            physical(rng.randrange(1<<H,1<<(H+3))+H,H)
    print(dict(stats),'ok')
