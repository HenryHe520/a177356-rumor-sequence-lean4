"""Exact checks of the block construction, one-window optimization and input changes."""
from itertools import combinations
from math import log2
from random import Random
import numpy as np


def laws(n):
    p = [None, np.ones(1)]
    for s in range(2, n+1):
        q = np.repeat(p[-1], 2)*.5
        q[:s-2] += q[s:]
        p.append(q[:s].copy())
    return p


def build(a):
    first, last = min(a), max(a)
    z, f, blocks = {}, {}, []
    while first <= last:
        P = min(a[first], first-a[first])
        u = min(last, first+P.bit_length()-1) if P else first
        blocks.append((first,u))
        z[u] = np.arange(u)
        for s in range(u-1, first-1, -1):
            z[s] = z[s+1][(2*np.arange(s))%(s+1)]
        for s in range(first, u+1):
            f[s] = np.zeros(s, dtype=np.int8)
            f[s][np.argsort(z[s],kind="stable")[:a[s]]] = 1
            g = z[s] < a[s]
            Q = 1 << (u-s)
            assert abs(g.sum()-a[s]) <= 8*Q
            assert np.count_nonzero(g != np.roll(g,1)) <= 2*Q
            assert f[s].sum() == a[s]
            assert np.count_nonzero(g != f[s]) == abs(g.sum()-a[s])
        first = u+1
    return f, blocks


def cost(p,f):
    v = 0.
    for s in range(min(f)+1,max(f)+1):
        for e in (0,1):
            v += .5*np.dot(p[s-1], f[s-1] != f[s][(2*np.arange(s-1)+e)%s])
    return v


def optimum(p,a):
    first = min(a)
    for s in a:
        A = list(combinations(range(s), a[s]))
        B = np.zeros((len(A),s), dtype=np.int8)
        for r,X in enumerate(A):
            B[r,list(X)] = 1
        if s == first:
            dp = np.zeros(len(B))
        else:
            C = np.zeros((len(old),len(B)))
            for e in (0,1):
                y = B[:,(2*np.arange(s-1)+e)%s]
                C += np.sum((old[:,None,:]!=y[None,:,:])*p[s-1],axis=2)*.5
            dp = np.min(dp[:,None]+C,axis=0)
        old = B
    return min(dp)


def scales(a):
    D=V=0.
    p=None
    for s,z in a.items():
        m=min(z,s-z)
        D+=m/s/(1+log2(1+m))
        if p is not None:
            V+=abs(p-z/s)
        p=z/s
    return D,V


def run():
    rng=Random(674945)
    p=laws(2600)
    n=nr=0
    for case in range(70):
        a={s:rng.randrange(s+1) for s in range(3,11)}
        f,b=build(a)
        x=0
        for word in range(1<<9):
            r=0
            for s in range(2,11):
                y=(2*r+((word>>(s-2))&1))%s
                if s>=4:
                    x+=int(f[s-1][r]!=f[s][y])
                r=y
        c=cost(p,f)
        assert c==x/(1<<9)
        lower=optimum(p,a)
        assert lower<=c
        nr += int(c==lower)
        n+=1
    print("enumerated cases",n, "words",n*(1<<9), "exact optimum achieved",nr)
    print("type D V expected total blocks")
    for kind in range(7):
        a={}
        for s in range(128,2601):
            val=[s//2, 1, int(s**.5), max(0, s//4+70*(s%3-1)),
                 rng.randrange(s+1), (s//2 if s%211<20 else 0),
                 s if s%3 else 0][kind]
            a[s]=min(s,val)
        f,b=build(a)
        D,V=scales(a)
        c=cost(p,f)
        print(kind,round(D,5),round(V,5),round(c,5),len(b))
        assert c<=16*(1+D+V)
    total=0
    for v in range(13,130):
        f={v:np.array([rng.randrange(2) for i in range(v)])}
        for s in range(v-1,max(1,v-22),-1):
            f[s]=f[s+1][2*np.arange(s)%(s+1)]
        e=0.
        for s in range(min(f)+1,v+1):
            idx=2*np.arange(s-1)
            e+=.5*np.dot(p[s-1],f[s][idx%s]!=f[s][(idx+1)%s])
            total+=s-1
        assert abs(e-cost(p,f))<1e-12
    print("coherent single-bit edge tests",total)


if __name__=="__main__":
    run()
