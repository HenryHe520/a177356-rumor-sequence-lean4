"""Check the two reflections at each parity, with synchronized exact substitutions."""
import numpy as np


def advance(a, v, b):
    for t in range(a+1, b+1):
        v = (2*v) % t
    return v


def peak(d, head, L):
    row = np.zeros(1, dtype=np.int64)
    for j in range(d+head+1, d+L+1):
        row = np.stack((2*row, 2*row+j), axis=1).reshape(-1)
    u = np.bincount(row).argmax()
    return [int(x)+(1 << (L-head)) for x in np.flatnonzero(row == u)]


def comparisons(q, p, odd):
    assert q % 4 == 2 and (not odd or p % 2 == 0)
    s = 2*q
    target = q-int(odd)-p
    n = q-1
    half = q//2
    if odd:
        k = half + (((target-1)//2)*pow(2, -1, half) % half)
        a, b = (s-1, p), (s-3, k+n*(k % 2))
        shift = 6
    else:
        k = (target % 2)*half + ((target//2)*pow(2, -1, half)) % half
        a, b = (s, 2*p), (s-2, 2*k)
        shift = 3
    assert 0 <= k < n and (4*k+(k >= half)) % q == target
    for (t, x), (v1, v2) in zip((a, b), ((p, target), (target, p-shift))):
        assert 0 < x < t and x % 2 == 0
        assert advance(t, x, s) == 2*v1
        assert advance(t, t-x, s) == 2*v2
    return a, b


def check(d, L):
    U = peak(d, 2, L)
    s = d + 2**(L+10)
    q = s//2
    count = 0
    for odd in (False, True):
        used = set()
        for off in (range(104, 402, 12) if odd else range(103, 402, 9)):
            base = None
            for u in U:
                p = 512*u + off
                assert not odd or p % 2 == 0
                a, b = comparisons(q, p, odd)
                pairs = []
                for t, x in (a, b):
                    z = advance(t, x, s+L)
                    z2 = advance(t, t-x, s+L)
                    assert z > 0 and z2 > 0
                    assert z + z2 == s+L+2 - (2 << (s+L-t))
                    assert (t, x) not in used
                    used.add((t, x))
                    pairs.append((z, z2))
                assert pairs[0][1] == pairs[1][0]
                assert pairs[0][0] != pairs[1][1]
                if base is None:
                    base = pairs
                assert pairs == base
                count += 2
    print('offset', d, 'depth', L, 'size', len(U), 'paired comparisons', count, flush=True)
    return count


if __name__ == '__main__':
    print('total', sum(check(d, L) for d in (4, 12, 28) for L in (10, 12, 16, 20, 23)))
