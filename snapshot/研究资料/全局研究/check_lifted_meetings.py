"""Construct pairs by block completion. Independently replay the original map."""
import random
from collections import defaultdict
from itertools import product


def W(x):
    if x < 256:
        return sum((x & (1 << j))*j for j in range(8))
    cut = x.bit_length()//2
    hi = x >> cut
    return W(x-(hi << cut)) + ((W(hi)+cut*hi) << cut)


def J(d, x):
    return d*x-W(x)


def finish(j, r):
    """Use exact overlapping signed intervals at the base."""
    u = v = 0
    for i in range(j-1, 1, -1):
        lim = (i-2) << i
        if r > lim:
            u |= 1 << i
            r -= i << i
        elif r < -lim:
            v |= 1 << i
            r += i << i
        assert abs(r) <= lim and r % 8 == 0
    assert not r
    return u, v


def complete(g, r, rng):
    assert r % 8 == 0 and 3*abs(r) <= 2*((g-2) << g)
    j = g
    u = v = loss = 0
    ell = (g.bit_length()-1)//4
    while ell >= 1 and (j-ell)**2 >= g:
        k = j-ell
        if 3*(k+2*ell*(1<<ell)) > 4*(k-2):
            break
        a = (r+(k << (k-1)))//(k << k)
        if 4*abs(a) > 3*(1 << ell):
            break
        x = rng.randrange(max(0, a), (1 << ell)+min(0, a))
        y = x-a
        u |= x << k
        v |= y << k
        r -= (k*a+W(x)-W(y)) << k
        assert 3*abs(r) <= 2*((k-2) << k)
        loss += 2
        j = k
    a, b = finish(j, r)
    return u+a, v+b, max(0, g-j-loss)


def highs(L, d, A, B):
    g = L-2*(L.bit_length()-1)
    while (g-2)*L*(1 << g) < (7 << L):
        g += 1
    N = 1 << (L-d)
    M = 1 << L
    end = (9*M//(8*L)) >> g
    assert 7*M <= L*((g-2) << g) <= 15*M
    def value(i):
        return (g*i+W(i)) << g
    def lower(z):
        lo, hi = 0, end
        assert 0 <= z <= value(hi)
        while lo+1 < hi:
            p = (lo+hi)//2
            if value(p) <= z:
                lo = p
            else:
                hi = p
        return lo
    b = lower(B*N+N//4)
    target = value(b)+(A-B)*N
    a = lower(target)
    if value(a+1)-target < target-value(a):
        a += 1
    return g, a << g, b << g, target-value(a)


def replay(L, Q, d, X, Y, c, x, y, w, v):
    M = 1 << L
    S = Q*M
    assert 0 < x < S-L and 0 < y < S-L
    for m in range(S-L+1, S+d+1):
        x, y = 2*x, 2*y
        f, g = int(x >= m), int(y >= m)
        p, q = (w, v) if m <= S else (X, Y)
        i = S-m if m <= S else S+d-m
        assert f == ((p >> i) & 1) and g == ((q >> i) & 1)
        x, y = x % m, y % m
        assert x and y
        if m < S+d:
            assert x != y and x+y != m+2, (m, L, d)
    assert x == y
    assert M <= 16*(x+J(d, X)-c*M) <= 7*M
    return x

def pairs(d):
    earlier = defaultdict(list)
    for X in range(1 << d):
        key = J(d, X)
        for Y in earlier[(key, 1-(X&1))]:
            yield X, Y
        earlier[(key, X&1)].append(X)


def test(L, Q, d, count, repeats):
    rng = random.Random(99481+L+d+Q)
    total = checked = 0
    minpower = L
    assert L >= 128*(1 << d)
    opts = list(pairs(d))
    assert opts
    for X, Y in rng.sample(opts, min(count, len(opts))):
        rset = set()
        for c in range(Q):
            p, A = divmod(Q*X+c, 1 << d)
            q, B = divmod(Q*Y+c, 1 << d)
            g, a, b, r = highs(L, d, A, B)
            generated = set()
            for _ in range(repeats):
                u, v, power = complete(g, r, rng)
                minpower = min(minpower, power)
                assert W(u)-W(v) == r
                w, z = a+u, b+v
                if (w, z) in generated:
                    continue
                generated.add((w, z))
                endpoint = replay(L, Q, d, X, Y, c, Q*w+p, Q*z+q, w, z)
                assert endpoint not in rset
                rset.add(endpoint)
            checked += len(generated)
        total += 1
    print("L Q d", L, Q, d, "pairs checked", total, "meetings", checked,
          "guaranteed log2 count per cell >=", minpower, flush=True)


if __name__ == "__main__":
    print("equal-weight pairs by length", [(d, sum(1 for _ in pairs(d))) for d in range(1, 19)])
    rng = random.Random(509)
    for g in (128, 768, 2048, 5000, 32768, 65536):
        lim = ((g-2) << g)//12
        for i in range(-2, 10):
            t = 8*(lim if i == -2 else -lim if i == -1 else rng.randint(-lim, lim))
            a, b, _ = complete(g, t, rng)
            assert W(a)-W(b) == t
    print("signed block checks passed", flush=True)
    for params in ((16384, 1, 2, 1, 3), (16384, 3, 2, 1, 2), (16384, 4, 2, 1, 2),
                   (8192, 2, 6, 5, 2), (32768, 1, 8, 3, 1), (32768, 5, 8, 2, 1)):
        test(*params)
