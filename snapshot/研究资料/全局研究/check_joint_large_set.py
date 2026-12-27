"""Finite checks on the joint large-value set and collision statistics."""
from itertools import product
from collections import Counter
from fractions import Fraction


def inc(s,h):
    a = [0]
    for j in range(h):
        a.extend([v+((s-j)<<j) for v in a])
    vals = Counter(x%(1<<h) for x in a)
    half = 1<<(h-1)
    r = [(vals[v]-vals[v+half])//2 for v in range(half)]
    return r+[-t for t in r]


def counts(h):
    d = 1<<h
    total = peak = diag = 0
    for s in range(d):
        r = inc(s,h)
        z = [sum(a*b for a,b in zip(r,r[k:]+r[:k])) for k in range(d)]
        diag += z[0]
        assert max(map(abs,z)) == z[0]
        hits = sum(abs(y)*4>=d for y in z)
        total += hits
        peak = max(peak, hits)
    assert 2*diag == d*d
    print("h",h,"count at 1/4",total,"max row",peak,"diag average",Fraction(diag,d*d))


def collisions(t,L):
    total = diff = sync = 0
    recip = Fraction(0)
    for e in product(range(2),repeat=L):
        v = list(range(t))
        for i,a in enumerate(e,t+1):
            v = [(2*x+a)%i for x in v]
        cnt = Counter(v)
        v2 = sum(n*n for n in cnt.values())
        assert v2*len(cnt)>=t*t
        total += v2
        recip += Fraction(1,len(cnt))
        diff += len(cnt)
        sync += int(len(cnt)==1)
    C = Fraction(total,t<<L)
    assert sync<=recip and recip/(1<<L)<=C/t
    return C,recip/(1<<L),Fraction(sync,1<<L)


if __name__ == "__main__":
    for h in range(1,9):
        counts(h)
    for t,L in [(5,8),(8,10),(12,11),(20,12),(31,12),(40,12)]:
        C,inv,hit = collisions(t,L)
        print((t,L),"C",C,"mean reciprocal",inv,"sync",hit)
