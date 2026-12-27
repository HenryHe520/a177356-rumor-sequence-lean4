"""Compare exact coalescence statistics with formal preimages, including overflows."""
from collections import Counter
from fractions import Fraction
import numpy as np


def check(N, h):
    q = 1 << h
    x = np.arange(q, dtype=np.int64)
    w = sum(j * (x & (1 << j)) for j in range(h))
    stats = Counter()
    first_total = 0
    for s in range(N, 2*N):
        t = s-h
        y = np.arange(1,t+1,dtype=np.int64)
        for m in range(t+1,s):
            y = 2*y % m
        z = 2*y % s
        b = np.bincount(z,minlength=s)
        pre = np.bincount(y)
        first = b@b-pre@pre
        assert first == 2*np.bincount(z[2*y<s],minlength=s)@np.bincount(z[2*y>=s],minlength=s)
        if s%2 or (h>=3 and s%8==4):
            assert first==0
        first_total += int(first)
        a=(w-s*x)&(q-1)
        p0,p1=[np.bincount(a[i::2],minlength=q) for i in (0,1)]
        p = p0+p1
        full = p[np.arange(s)&(q-1)]
        assert np.all(b<=full)
        bad = set(np.nonzero(b!=full)[0].tolist())
        positions={0}
        if bad:
            for i in range(t,s):
                u=i
                for j in range(i+1,s+1):
                    u=2*u%j
                positions.add(u)
            assert bad<=positions
        assert first<=2*(p0@p1)*((s+q-1)//q)
        if s%2 or (h>=3 and s%8==4):
            assert p0@p1==0
        stats["exceptions"]+=len(bad)
        stats["starts"]+=t
        stats["zero first possible"]+=int(first==0)
        stats["formal first"]+=int(2*(p0@p1))
        assert int(b.max())**5*s < (1<<63)
        for d in range(2,6):
            stats[d]+=int((b**d).sum())
    print("N h starts exceptions no_first",N,h,stats["starts"],stats["exceptions"],stats["zero first possible"])
    print("new pairs per start, weighted by starts",first_total/stats["starts"],"formal unweighted",stats["formal first"]/q/N)
    print("C_2 through C_5 weighted by starts",*(stats[d]/stats["starts"] for d in range(2,6)))
    return stats["starts"]


def periods(H):
    for h in range(1,H+1):
        q = 1<<h
        x = np.arange(q,dtype=np.int64)
        w = sum(j*(x & (1<<j)) for j in range(h))
        g=[]
        for s in range(q):
            v = (s*x-w)&(q-1)
            a,b=[np.bincount(v[r::2],minlength=q) for r in (0,1)]
            g.append(2*int(a@b))
        assert sum(g)*2==q*q
        if h>1:
            assert all(g[i]+g[i+q//2]==4*old[i] for i in range(q//2))
        old=g
        print("h even_zero/num_even max_g",h, g[::2].count(0), q//2,Fraction(max(g),q))


if __name__=="__main__":
    periods(12)
    print("all starts",sum(check(n,h) for n,h in [(32,4),(128,7),(256,9),(512,10),(1024,13),(2048,14)]))
