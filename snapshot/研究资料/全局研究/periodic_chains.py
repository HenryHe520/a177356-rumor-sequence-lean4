"""Rational obstructions for a small dictionary in adjacent windows.
Compute an upper bound by allowing the integer multiplying each rational to vary freely.
"""
from collections import defaultdict, Counter
from math import gcd,lcm
from functools import lru_cache
from itertools import product
from time import monotonic
from pathlib import Path
import argparse


def size(l):
    m=int(2**(0.601*l))
    assert m**1000<=2**(601*l)<(m+1)**1000
    return m


@lru_cache(None)
def primeinfo(r):
    seen=set()
    reps=[]
    lengths=[]
    for a in range(1,r):
        if a in seen:continue
        reps.append(a)
        x=a
        d=0
        while x not in seen:
            seen.add(x)
            x=x*2%r
            d+=1
        assert x==a
        lengths.append(d)
    assert len(set(lengths))==1 and len(seen)==r-1
    o=lengths[0]
    assert pow(2,o,r*r)!=1
    return o,reps


def groups(m):
    primes=[]
    for r in range(3,m+1,2):
        if all(r%t for t in primes):
            primes.append(r)
            primeinfo(r)
    def walk(b,p,factors,end):
        for t,r in enumerate(primes[:end]):
            e=1
            o=primeinfo(r)[0]
            f=r
            while b*f<=m**5:
                q,h=b*f,lcm(p,o)
                g=q//gcd(q,h)
                if g>m:break
                z=factors+[(r,f,o)]
                yield q,h,z
                yield from walk(q,h,z,t)
                f*=r
                e+=1
                o*=r
    yield from walk(1,1,[],len(primes))


def representatives(b,p,factors):
    q=1
    t=1
    reps=[0]
    phi=1
    for r,f,o in factors:
        y=pow(q,-1,f)
        right=[]
        for w in primeinfo(r)[1]:
            for j in range(gcd(t,o)):
                right.append(w)
                w=w*2%f
        reps=[x+q*((w-x)*y%f) for x in reps for w in right]
        phi*=f-f//r
        q*=f
        t=lcm(t,o)
    assert q==b and t==p and len(reps)*p==phi
    return reps


def orbit(a,b,l,m,p=None,prior=None):
    words=set() if prior is None else set(prior)
    x=a
    j=0
    small=a
    while True:
        words.add((x<<l)//b)
        if len(words)>m:return None
        x=x*2%b
        j+=1
        small=min(x,small)
        if x==a:break
    assert p is None or p==j
    return small,j,frozenset(words)


def filtered(l,check=False):
    start=monotonic()
    m=size(l)
    nodes={}
    counts=Counter()
    for b,p,fct in groups(m):
        counts['q']+=1
        reps=representatives(b,p,fct)
        counts['orbits']+=len(reps)
        if check and b<50000:
            whole=[False]*b
            for r in reps:
                x=r
                for _ in range(p):
                    assert not whole[x]
                    whole[x]=True
                    x=x*2%b
                assert x==r
            assert all((gcd(i,b)==1)==v for i,v in enumerate(whole))
            counts['small']+=1
        for a in reps:
            trial=orbit(a,b,l,m,p)
            if trial is None:continue
            x,_,w=trial
            assert (x,b) not in nodes
            nodes[x,b]=(p,w)
    print("l",l,"m",m,"groups",counts['q'],"orbits",counts['orbits'],"remain",len(nodes),
          "max b,p",max([b for x,b in nodes] or [0]),max([o for o,w in nodes.values()] or [0]),
          "edges",sum(b for x,b in nodes),"seconds",round(monotonic()-start,2),flush=True)
    return nodes

def later(x,b,p):
    # rho(x/b) = sum_{i>=0} 2^{-i} frac(2^i x/b).
    v=x
    a=0
    for j in range(p):
        a=2*a+v
        v=2*v%b
    assert v==x
    n=(1<<p)-1
    D=n*b
    for j in range(b):
        z=(j*n-2*a)%D
        t=gcd(z,D)
        y,d=z//t,D//t
        assert d>1 and d%2==1
        assert (n*y*b+p*x*d)%(d*b)==0
        yield y,d


def paths(l,check=False):
    nodes=filtered(l,check)
    m=size(l)
    arcs={}
    total=0
    for a,(p,w) in nodes.items():
        edges={}
        for y,d in later(*a,p):
            z=orbit(y,d,l,m,prior=w)
            if z is None:continue
            edges[z[0],d]=z[2]
        arcs[a]=edges
        total+=len(edges)
    record=[]
    def visit(path,w):
        nonlocal record
        if len(path)>len(record):record=path
        for b,u in arcs.get(path[-1],{}).items():
            assert b not in path
            if len(w|u)<=m:visit(path+[b],w|u)
    for a,(p,w) in nodes.items():visit([a],w)
    if not record and l>=2:record=[(1,3)]
    print("chain",l,"arcs",total,"longest",len(record),"example",record,flush=True)
    return len(record)


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("--max",type=int,default=10)
    args.add_argument("--check",action="store_true")
    opt=args.parse_args()
    assert 1<=opt.max<=13
    for l in range(1,opt.max+1):paths(l,opt.check)
