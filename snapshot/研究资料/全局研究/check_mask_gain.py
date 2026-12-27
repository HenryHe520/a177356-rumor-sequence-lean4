"""Exact verification of the mask projection inequality; no Fourier rounding."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from random import Random

def costs(H, p, q):
    assert 0<p<=6*q
    c=[None]
    delta=q
    for l in range(1,H//2+1):
        for t in range(1<<(l-1),1<<l):
            r = t*p%q
            delta=min(delta,r,q-r)
        c.append(Fraction(delta<<l, (delta<<l)+10*q))
    return c

def estimate(H, M, C):
    # Maximize the product of any number of disjoint block gains.
    best=[Fraction(1)]
    for end in range(1,H+1):
        mx=best[-1]
        for l in range(1,end//2+1):
            mask=(1<<l)-1
            diff=((M>>(end-l))&mask).bit_count()-((M>>(end-2*l))&mask).bit_count()
            if diff <= 4:
                continue
            mx=max(mx,best[end-2*l]*C[l]*(1<<(diff-4)))
        best.append(mx)
    return best[-1]

def verify(H,M,p,q,C,stats):
    f=estimate(H,M,C)
    u=M.bit_count()
    entries=[0]
    for j in range(H):
        if M>>j&1:
            entries += [x+(1<<j) for x in entries]
    vals=[p*y//q for y in entries]
    count=len({x+v for x in entries for v in vals})
    assert f * (1<<u) <= count
    stats["tables"] += 1
    stats["pairs"] += 1<<(2*u)
    if f>1:stats["gain"] += 1

def main():
    seed=Random(181)
    stats=Counter()
    for H in range(2,9):
        for p,q in [(1,1),(1,13),(3,7),(5,2),(31,22),(6,1),(17,12)]:
            C=costs(H,p,q)
            for M in range(1<<H):
                verify(H,M,p,q,C,stats)
    print("small",dict(stats),flush=True)
    stats=Counter()
    H=32
    for p,q in [(isqrt(2<<108),1<<54),(10946,6765),(65539,65537),(1,131071)]:
        C=costs(H,p,q)
        for width in (9,10):
            for pos in range(width,H-width+1,3):
                verify(H,((1<<width)-1)<<pos,p,q,C,stats)
        for _ in range(10):
            M=sum(1<<j for j in seed.sample(range(H),9))
            verify(H,M,p,q,C,stats)
    print("large",dict(stats))

if __name__=="__main__":
    main()
