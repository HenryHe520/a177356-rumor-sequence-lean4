"""Independent finite checks of extension accounting and empty intervals."""
from math import log, comb, factorial
from random import Random
from itertools import combinations
from fractions import Fraction as F

import numpy as np
from check_tilted_tail import history, W


def extensions():
    tests=0
    for j in range(4,13):
        for g in range(1,5):
            h=j+g
            baseline=np.tile(history(j,0,j),1<<g)
            values=np.stack([history(j,y<<j,h) for y in range(1<<g)])
            assert np.array_equal(np.sum(values,axis=0),baseline*(1<<g))
            assert np.all(values[:,baseline==0]==0)
            tests+=values.size
    print("extension identities (including zero rows)",tests)


def physical():
    checked=0
    counts=0
    rng=Random(201842)
    for _ in range(180):
        j=rng.randrange(2,9)
        g=rng.randrange(0,5)
        y=rng.randrange(1,7)
        t=rng.randrange(2**(j+1)*(y+2**g),2**(j+1)*(y+2**g)+51)
        if t>1000 and rng.randrange(4):
            continue
        s0=(t+j)%(1<<(j+g))
        r=int(history(j,y<<j,j+g)[t%(1<<(j+g))])
        expected=0
        for z in range(1,t-g+1):
            w=z
            for l in range(t-g+1,t+1):
                w=2*w%l
            tau=0
            while tau<j and w!=y<<tau:
                tau+=1
                w=2*w%(t+tau)
            expected+=tau==j and w==y<<j
            checked+=1
        assert expected==r
        a=(j+g+1)//2
        sigma=s0%(1<<a)
        high=s0>>a
        cut=0
        for u in range(1,1<<a,2):
            delta,remainder=divmod(W(u)-u*sigma-(y<<j),1<<a)
            if remainder:
                continue
            v=delta-u*high
            cut+=sum(((sigma-a)*b-W(b)-v)%(1<<(j+g-a))==0 for b in range(1<<(j+g-a)))
        assert cut==r
        counts+=1
    print("actual initial states, independent group cuts",checked,counts)


def empty_runs():
    checks=0
    for m in range(2,13):
        for r in range(1,m):
            totals=[0]*5
            for word in range(1<<m):
                bits=[(word>>k)&1 for k in range(m)]
                d=[k for k in range(m-r) if bits[k] and sum(bits[k+1:k+r+1])==0]
                assert all(j-i>r for i,j in zip(d,d[1:]))
                for a in range(5):
                    totals[a]+=comb(len(d),a)*factorial(a)
                # Place one point at an arbitrary interior fraction in each occupied bin.
                points=[0]+[3*k+1+(k%2) for k in range(m) if bits[k]]+[3*m]
                gap=max(j-i for i,j in zip(points,points[1:]))
                if d:
                    assert gap>=3*r
                if gap>3*(r+2) and points[1]<=3*(r+2):
                    assert d
                checks+=1
            for a in range(5):
                # a separated starts chosen without order; the first and following r cells are fixed.
                count=comb(m-r*a,a) if m-r*a>=a else 0
                expected=F(count*factorial(a),1<<(a*(r+1)))
                assert F(totals[a],1<<m)==expected
    print("gap endpoints and exact factorial moment counts",checks)


def census(h=20):
    count=np.zeros(1<<h,dtype=np.int16)
    last=np.ones(1<<h,dtype=np.int16)
    mx=np.ones(1<<h)
    for j in range(1,h+1):
        n=1<<j
        x=np.arange(1,n,2,dtype=np.int64)
        w=np.zeros_like(x)
        for k in range(1,j):
            w+=(x&(1<<k))*k
        inv=x.copy()
        for _ in range(5):
            inv=inv*(2-x*inv)%n
        hit=np.zeros(n,dtype=bool)
        hit[(w*inv-j)%n]=True
        count.reshape(-1,n)[:,hit]+=1
        right=last.reshape(-1,n)
        ratios=mx.reshape(-1,n)
        ratios[:,hit]=np.maximum(ratios[:,hit],j/right[:,hit])
        right[:,hit]=j
        if j in (4,8,12,16,h):
            print("j, mean layers, variance, median maximal ratio, void fraction",
                  j,round(count.mean(),7),round(count.var(),7),
                  round(np.median(np.maximum(mx,j/last)),7),round((count==0).mean(),7))
    print("finite census only, not an estimate of limiting constants")


if __name__=="__main__":
    extensions()
    physical()
    empty_runs()
    census()
