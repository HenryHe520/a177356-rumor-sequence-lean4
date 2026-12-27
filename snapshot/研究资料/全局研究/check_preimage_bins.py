"""Direct tests for 任意终点的前驱同时覆盖区间和同余类.md."""
import math
import numpy as np
from sympy import factorint


def extend(a, n, b, m):
    """Merge compatible conditions x=a mod n, x=b mod m."""
    g = math.gcd(n, m)
    assert (b-a) % g == 0
    return a+n*((b-a)//g*pow(n//g, -1, m//g) % (m//g)), n*(m//g)


def position(q, c, ell, i, a, e):
    factors = sorted(factorint(q).items())
    v = max([e]+[((p-1)&(1-p)).bit_length()-1 for p, _ in factors])
    j, n = a, 1 << v
    for p, exponent in factors:
        n = math.lcm(n, p-1)
        for b in range(1, exponent+1):
            d = p**b
            assert n % ((p-1)*(d//p)) == 0
            j, n = extend(j, n, (pow(2, j+ell+i, d)-c) % d, d)
    j += n
    assert (j-a) % (1<<e) == 0 and j > a
    assert (c+j-pow(2, j+ell+i, q)) % q == 0
    return j


def odd_checks():
    total = 0
    for q in list(range(3, 501, 2))+[3**8*7**4*13, 5*11*23*47, 3*7*43*173]:
        for a in range(8):
            for i in range(13):
                ell = (i+q) % 4
                e = 3+(q+a+i) % 11
                c = (7*a+13*i) % q
                position(q, c, ell, i, a, e)
                total += 1
        r = np.bincount(np.arange(4096, dtype=np.int64)*pow(2, 19, q) % q, minlength=q)
        assert r.min() == 4096//q and r.max() == (4096+q-1)//q
    print("odd positions checked", total)


def test(m, n, k, ell, B):
    u = m-n
    Q = 1 << ell
    bins = Q << k
    hist = np.zeros((m, bins), dtype=np.int16)
    first = np.zeros(bins, dtype=np.int64)
    # Max possible counts are below 2^(n/2+1) here.
    # A bit at an odd layer is forced in the backwards recurrence.
    assert n <= 21 and m % (1 << (n+ell)) == 0 and m+2 >= 3 << n
    for left in range(0, u, 1 << 18):
        r = np.arange(left, min(left+(1<<18),u), dtype=np.int32)
        z = r
        prefix = np.zeros(len(z), dtype=np.int32)
        for j in range(1, n+1):
            y = 2*z
            bit = (y >= u+j)
            z = y-bit.astype(np.int32)*(u+j)
            if j <= k:
                prefix = 2*prefix+bit
        key = Q*prefix+r%Q
        np.add.at(hist, (z, key), 1)
        first += np.bincount(key[(z == 0) & bit], minlength=bins)
    assert first.min() == first.max() and first.min() >= 1 << (B-1)
    lo, hi = hist.min(axis=1), hist.max(axis=1)
    assert hist.sum(dtype=np.int64) == u
    assert np.all(lo[hi>0] >= 1 << (B-1))
    assert np.all((hi-lo)*(1 << (B-1)) <= lo)
    bad = np.flatnonzero(lo != hi)
    for z in bad:
        assert int(m+2-z).bit_count() == 1
    print("m,n,k,ell,B", m,n,k,ell,B, "reached", int((hi>0).sum()),
          "first per bin", int(first.min()), "unequal by gap",
          [(int(m+2-z),hist[z].tolist()) for z in bad], flush=True)


if __name__ == "__main__":
    odd_checks()
    test(64, 4, 1, 0, 1)  # positions 2,4
    test(4 << 20, 20, 1, 0, 2)  # 2,4,20
    test(4 << 20, 20, 1, 1, 1)  # 2,4,20
    test(4 << 21, 21, 2, 0, 1)  # 3,5,21
    test(4 << 21, 21, 1, 0, 1)  # s=0, L=1
    test(4 << 21, 20, 1, 0, 1)  # s=1, L=1
    print("passed")
