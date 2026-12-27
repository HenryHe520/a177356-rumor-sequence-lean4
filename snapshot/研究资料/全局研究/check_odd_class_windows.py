"""Odd factors in the residue test and biased products of individual bits."""
import numpy as np
from collections import Counter
from random import Random
from check_switches import words,e
rng=Random(2892)
counts=Counter()
W=[np.array(words(h)) for h in range(14)]

def powword(s,j):
    return s*np.arange(1<<j)-W[j]

def one(s,j,D,a,q,c,pattern,cut):
    # v denotes the target power-of-two residue, u the independent odd residue
    L=j+a
    C=1<<L
    V=np.arange(C)
    odd=0 if q==1 else rng.randrange(q)
    shift=c<<j
    u=odd+shift
    act=powword(s,j)
    ok=((np.arange(1<<j)>>(j-D))==pattern)&((act-u)%q==0)
    arr=np.bincount(act[ok]%C,minlength=C)[(V+shift)%C]
    via=np.zeros(C,dtype=complex)
    pred=np.zeros(C,dtype=complex)
    for f in range(q):
        P=np.ones(1,dtype=complex)
        prev=np.ones(1,dtype=complex)
        tail=1
        for i in range(L):
            wt=e(f*((s-i)*(1<<i)%q)/q)
            w0,w1=1,wt
            if i>=j-D:
                if (pattern>>(i-(j-D)))&1:w0=0
                else:w1=0
            P=np.r_[w0*P,w1*P]
            Q=1<<(i+1)
            U=np.zeros(Q,dtype=complex)
            np.add.at(U,powword(s,i+1)%Q,P)
            delta=U-(w0+w1)/2*np.tile(prev,2)
            assert abs(delta[:Q//2]+delta[Q//2:]).max()<1e-9
            counts['increments']+=1
            prev=U
            if i>=cut:tail*=(w0+w1)/2
            if i==cut-1:Y=U.copy()
        shifted=e(-f*(u%q)/q)/q
        via+=U[(V+shift)%C]*shifted
        pred+=Y[V%(1<<cut)]*tail*shifted
    assert np.max(abs(via-arr))<1e-8
    assert np.max(abs(arr.reshape(-1,1<<cut).mean(axis=0)-pred[:1<<cut]))<1e-8
    counts['cells']+=C
    counts['tests']+=1

for _ in range(550):
    j=rng.randrange(4,11)
    D=rng.randrange(1,j-1)
    a=rng.randrange(3)
    q=rng.randrange(1,24,2)
    one(rng.randrange(1<<12),j,D,a,q,rng.randrange(q<<a),rng.randrange(1<<D),
        rng.randint(1,j-D))
for q in range(3,200,2):
    L=q.bit_length()+3
    for _ in range(60):
        f=rng.randrange(1,q)
        s=rng.randrange(q)
        k=rng.randrange(100)
        phases=[min(x,q-x)/q for i in range(k,k+L) for x in [(f*(s-i)*(1<<i))%q]]
        assert max(phases)>=1/12
        counts['odd runs']+=1
print(dict(counts),'ok')
