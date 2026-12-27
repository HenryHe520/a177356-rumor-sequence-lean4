"""Finite checks for the three grid measures and for real moment ratios.
All counts are integers until the moment itself is evaluated.
"""
from itertools import product
from math import fsum, isclose
from collections import Counter
import numpy as np

def fwd(x,e,i):
    out=[0]*(i+2)
    for v,a in enumerate(x):
        for b in [0,1]:
            w=2*v+e-i*b
            if 0<=w<=i+1: out[w]+=a
    return out

def literal(a,t,last,period):
    w=Counter()
    for b in product([0,1], repeat=last-t):
        d=sum(i*u*2**(last-i) for i,u in enumerate(b,t+1))
        for j,c in a.items():
            key=j*2**(last-t)+d
            if period:key%=period*2**(last-t)
            w[key]+=c
    return w

def compare():
    qs=(1,1.1,1.5,2,2.5,3.75)
    tests=mom=0
    for t,p,a in [(0,0,{0:1}),(3,0,{-3:3,0:1,5:4}),
                  (2,1,{0:1}),(4,3,{0:2,1:5,2:0})]:
        for m in range(t,t+10):
            raw=literal(a,t,m,p)
            P=p*2**(m-t)
            # the initial range is enlarged by exactly t+1 on the right
            J=range(p) if p else range(min(a),max(a)+t+2)
            def v0(r):return a.get(r%p if p else r,0)
            def v(r):return raw.get(r%P if P else r,0)
            rows=[]
            for j in J:
                for word in product([0,1],repeat=m-t):
                    z=j
                    x=[v0(j-h) for h in range(t+2)]
                    for i,e in enumerate(word,t+1):
                        x=fwd(x,e,i)
                        z=2*z+e
                    assert x==[v(z-h) for h in range(m+2)]
                    tests+=1
                    rows.append(x)
            for q in qs:
                exact=fsum(c**q for c in raw.values())
                inside=fsum(c**q for row in rows for c in row)
                assert isclose(inside,(m+2)*exact,rel_tol=1e-12)
                mom+=1
    print("literal grid vectors",tests,"real moment identities",mom)

def count_p(m,periodic):
    size=2**m if periodic else 2**(m+1)
    p=np.ones(1,dtype=np.int64)
    for i in range(1,m+1):
        k=len(p)
        nex=np.zeros(2*k if periodic else 2*k+i-1,dtype=np.int64)
        nex[:2*k:2]+=p
        if periodic:nex+=np.roll(nex,i)
        else:nex[i:i+2*k:2]+=p
        p=nex
    if not periodic:assert len(p)+m+1==size
    assert p.sum()==2**m
    if periodic:
        r=np.concatenate([p[-m-1:],p])
        cum=np.cumsum(r)
        h=cum[m+1:].copy()
        h[1:]-=cum[:len(h)-1]
    else:
        cum=np.cumsum(np.pad(p,(1,m+1)))
        h=cum[1:].copy()
        h[m+2:]-=cum[1:len(h)-m-1]
    assert len(h)==size and h.sum()==(m+2)*2**m and h.min()>=1
    return p,h

def projected(n,m):
    # Group all prefixes of length m by the exact F_m value. The first
    # n grid digits come from truncating the resulting partial weighted sum.
    p,h=count_p(m,False)
    a=p.astype(float)**2
    b=h.astype(float)**2
    def distribution(z):
        z=np.pad(z,(0,2**(m+1)-len(z)))
        return z.reshape(2**(n+1),-1).sum(axis=1)/z.sum()
    d,g=distribution(a),distribution(b)
    return abs(d-g).sum()/2

def estimate():
    for m in (8,12,16,20):
        p,h=count_p(m,False)
        r,g=count_p(m,True)
        print("m",m,"TV of two finite projections at depth 5",
              round(projected(5,m),9))
        for q in [1.0,1.25,1.5,2.,2.5,3.]:
            ra=np.sum(r.astype(float)**q)/np.sum(p.astype(float)**q)
            rb=np.sum(g.astype(float)**q)/np.sum(h.astype(float)**q)
            print(" q",q,"ratios A B",format(ra,".10f"),format(rb,".10f"))

def variance():
    # Deterministic equal-value averaging tested over all words.
    total=0
    for m in range(2,14):
        words=list(product([0,1],repeat=m))
        v=np.zeros(len(words),np.int64)
        y=np.array([sum((i+1)*b for i,b in enumerate(u[:2])) for u in words])
        prev=y.astype(float)
        for i in range(1,m+1):
            v=2*v+i*np.array([u[i-1] for u in words])
            if i<2: continue
            p=np.bincount(v)
            z=np.bincount(v,y)[v]/p[v]
            assert abs(np.mean((prev-z)**2)-(np.mean(prev**2)-np.mean(z**2)))<1e-11
            prev=z
            total+=1
    print("conditional square identities",total)

if __name__=="__main__":
    compare()
    variance()
    estimate()
