"""Exact integer lower bound using only small reduced dyadic denominators."""
import numpy as np
from fractions import Fraction
from decimal import Decimal, getcontext
from check_forced_min import short_denominators


def increments(k, maximum, cap=256):
    assert 1 <= k <= 13 and maximum <= 1000
    K = 1 << k
    base = short_denominators(k, k)
    total = int(base.sum())
    yield k, total, total
    for h in range(k+1, maximum+1):
        delta = 0
        for a in range(0, K, cap):
            # t=-h+2^(h-k)u. At i=k+d>k, the divisibility condition
            # 2^d | t+i is independent of u, and implies 2^d <= h-i.
            u = np.arange(a, min(a+cap,K), dtype=np.int64)
            c = np.zeros((len(u),K), dtype=np.int32)
            c[:,0] = 1
            rows = np.arange(len(u))[:, None]
            cols = np.arange(K)
            mult = 0
            for i in range(1,h):
                d = max(i-k,0)
                if (h-i) % (1<<d):
                    continue
                m = (u << min(h-i,k)) - (((h-i)<<max(k-i,0)) >> d)
                c += c[rows, (cols-m[:,None]) & (K-1)]
                mult += 1
            assert mult < 29 and np.all(c.sum(axis=1) == (1 << mult))
            low = np.min(np.where(c>0,c,1<<30), axis=1)
            c += c[rows,(cols-u[:,None]) & (K-1)]
            new = np.min(np.where(c>0,c,1<<30), axis=1)
            assert (new >= low).all()
            delta += int((new-low).sum())
        total = total*2 + delta
        yield h, delta, total


if __name__ == "__main__":
    getcontext().prec = 42
    for k in (6, 7, 8, 9):
        for h, delta, numerator in increments(k, 100):
            if h <= 17:
                assert numerator == int(short_denominators(h,k).sum())
            if delta and h >= 18:
                print("k h new", k, h, delta)
        print("k h mean", k,h,Fraction(numerator,1<<h), Decimal(numerator)/(1<<h), flush=True)
