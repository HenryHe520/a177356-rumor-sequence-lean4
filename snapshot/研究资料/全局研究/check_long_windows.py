"""Finite checks of the window bijection, the detected cell events, and prefix counts.
The small n examples are diagnostics, not tests of the asymptotic range restrictions.
"""
from math import prod, ceil, log2
import numpy as np


def Wtab(L):
    out = np.zeros(1 << L, dtype=np.int64)
    for j in range(L):
        out[1 << j:2 << j] = out[:1 << j] + (j << j)
    return out


def prefix_counts(a, h):
    t = a + h
    v = np.arange(1 << h, dtype=np.int64)
    left = t * v - Wtab(h)
    q = (a + 2) << h
    dif = np.bincount(left, minlength=q+1) - np.bincount(left+t+2, minlength=q+1)
    H = dif.cumsum()[:-1]
    assert H.min() == 1 and H.sum() == ((t+2) << h)
    return H


def no_fork(a, h):
    # Propagate subprobabilities of the unique surviving prefix, excluding all forks.
    v = np.full(a + 2, 1.0 / (a + 2))
    for m in range(a+1, a+h+1):
        d = v.repeat(2) / 2
        v = np.zeros(m+2)
        v[:m] = d[:m]
        v[2:] += d[m+2:]
    return v.sum()


def check_cells():
    for a in range(0, 31):
        H = np.ones(a+2, dtype=np.int64)
        for h in range(1, 14):
            prev, H = H, prefix_counts(a,h)
            assert np.all(prev.repeat(2) <= H) and np.all(H <= 2*prev.repeat(2))
            assert abs(no_fork(a,h) - (H == 1).mean()) < 1e-12
    print("prefix counts verified for 0 <= a <= 30, 1 <= h <= 13")
    print("a h P[H=1] a/(a+h) single-cell TV contribution")
    for a in (16, 64, 256, 1024, 4096):
        for h in (a//4, a, 2*a):
            p = no_fork(a,h)
            print(a, h, f"{p:.8f} {a/(a+h):.8f} {p*h/(a+h+2):.8f}")


def windows(n, b, L, a):
    S = (1 << n) + a - L
    m = S
    w = Wtab(L)
    z = np.arange(1, S+1, dtype=np.int64)
    safe = (z>2) & (z<m)
    mask = (1<<L)-1
    def step(h):
        nonlocal m,z,safe
        u = np.zeros(S, dtype=np.int64)
        for _ in range(h):
            m += 1
            z *= 2
            bit = z>m
            z -= m*bit
            safe &= (z>2) & (z<m)
            u = u*2 + bit
        return u
    U = step(L)
    key = U.copy()
    assert L <= n and 2**L >= a+(b-1)*n+2
    bases = [a+i*n+2 for i in range(b)]
    rs = []
    for i, base in enumerate(bases):
        oldz = z.copy()
        if i == 1:
            z1, m1 = oldz, m
        A = step(n)
        r = oldz - A
        V = A & mask
        assert np.all((r >= 1) & (r <= base))
        assert np.all(((w[U] - (base-2)*U - r) & mask) == V)
        key = key * base + r-1
        rs.append(r)
        U = V
    size = (1 << L)*prod(bases)
    counts = np.bincount(key,minlength=size)
    counts2 = np.bincount(key[safe],minlength=size)
    tv = abs(counts*size-S).sum()/(2*size*S)
    tv2 = abs(counts2*size-safe.sum()).sum()/(2*size*safe.sum())
    assert abs(tv-tv2) <= 1-safe.mean()+1e-14
    # Locate Y' on the uniform grid via independent codes. Check a deterministic
    # bound using rational enclosures of X1 at both ends of the z-bound.
    g = rs[0]*bases[1]-rs[1]
    for x in (z1,z1-2):
        assert np.all(np.abs(rs[1]*m1-x*bases[1])*n <= 3*m1*bases[1])
    assert g.min() >= 0 and g.max() < bases[0]*bases[1]
    grid = np.arange(bases[0]*bases[1],dtype=np.int64)
    q0,q1 = np.divmod(grid,bases[1])
    assert np.array_equal((q0+1)*bases[1]-(bases[1]-q1),grid)
    if n == 20 and b == 2:
        assert counts2.min() > 0
    if S >= 6*(1<<L)*prod(u+n-2 for u in bases):
        assert counts.min() > 0  # finite interval estimate, h=0
    if n == 20 and b == 3 and a == 0:
        assert counts2.min() == 0  # outside the long-window sufficient range
    print(n,b,L,a,size,(counts>0).sum(),(counts2>0).sum(),f"{tv:.7f}",f"{tv2:.7f}",counts.min(),counts.max())


if __name__ == "__main__":
    check_cells()
    print("n b L a groups seen safe TV TVsafe min max")
    for n,b,L in [(14,2,5),(18,2,5),(20,2,5),(20,2,8),(20,3,6)]:
        for a in sorted(set([0,1,L//2,L])):
            windows(n,b,L,a)
