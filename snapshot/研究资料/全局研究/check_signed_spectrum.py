"""Exhaustive small checks for cyclic shifts, plus an exact transfer bound."""
from itertools import product
from collections import defaultdict
from math import isqrt
from functools import lru_cache
import numpy as np

def check(t, e):
    h=len(e)
    M=1<<h
    assert t>=8*M
    good={}
    for w in product((-1,0,1),repeat=h):
        k=sum(((t+j)*v)<<(h-j) for j,v in enumerate(w,1))
        if k%M: continue
        i=k//M%t
        assert i not in good
        good[i]=w
    X=[]
    groups=defaultdict(list)
    for x in range(t):
        b=[]
        z=x
        for j,c in enumerate(e,1):
            q,z=divmod(2*z+c,t+j)
            assert q in (0,1)
            b.append(q)
        X.append(b)
        groups[z].append(x)
    pairs=defaultdict(set)
    for S in groups.values():
        for x in S:
            for y in S:
                i=(y-x)%t
                assert tuple(b-a for a,b in zip(X[x],X[y]))==good[i]
                pairs[i].add(x)
    assert pairs.keys()==good.keys()
    for i,S in pairs.items():
        w=sum(abs(a) for a in good[i])
        assert abs((len(S)<<w)-t)<=7*M
        if i:
            assert all((x+i)%t not in S for x in S)
    return len(good)-1

def direct():
    cases=0
    for h in range(1,7):
        M=1<<h
        for t in range(8*M,9*M):
            for e in (list(product(range(4),repeat=h)) if h<=3 else
                      [(0,)*h, (3,)*h, tuple(j%4 for j in range(h))]):
                check(t,e)
                cases+=1
        print('h',h,'cases through this length',cases)
    print('All cyclic sets agree with the signed description.')

def proof(L, steps):
    assert L > 2 and not (L & (L-1))
    S=1<<25

    @lru_cache(None)
    def bounds(i):
        """Enclose S*cos(pi*i/L) by monotonicity and the half-angle formula."""
        if not 0<=i<=L:
            j=i%(2*L)
            return bounds(min(j,2*L-j))
        if i==0:
            return S,S
        if i==L//2:
            return 0,0
        if i>L//2:
            a,b=bounds(L-i)
            return -b,-a
        a,b=bounds(2*i)
        return isqrt(S*(S+a)//2), isqrt(S*(S+b)//2)+1

    t=np.zeros(3*L,dtype=np.int64)
    for i in range(3*L):
        m=max(abs(S+2*v) for j in (i,i+1,i+2) for v in bounds(j))
        t[i]=(m+2)//3
    j,i=np.indices((L,L),dtype=np.int64)
    A=np.full_like(i,S)
    for n in range(1,steps+1):
        assert int(A.max())<50*S
        B=np.zeros_like(A)
        for c in range(2):
            k=i+j+c*L
            D=k//2%L
            E=(k+1)//2%L
            W=t[k]
            for b in range(2):
                U=(j+b*L)//2
                B+=W*np.maximum(A[U,D],A[U,E])
        A=(B+2*S-1)//(2*S)
        if n in (1,2,4,8,12,16,20,24,steps):
            print('boxes',L,'power',n,'max',int(A.max()),'/',S, 'ratio',A.max()/S,flush=True)
    return int(A.max()),S

if __name__=='__main__':
    direct()
    num,den=proof(256,20)
    assert 5*num<4*den
