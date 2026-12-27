"""Finite integer checks for affine odd-difference kernels and common input.
The asymptotic estimates are paper arguments. No empirical constants are fitted.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

P = 998244353
rng = Random(177356)


@lru_cache(None)
def words(h):
    data = []
    for w in product((0, 1, -1), repeat=h):
        d = sum(x << i for i, x in enumerate(w))
        u = sum(i * (x << i) for i, x in enumerate(w))
        data.append((d, u, w))
    assert len({(d, u) for d, u, _ in data}) == 3**h
    bins = Counter((d % (1 << h), u % (1 << h)) for d, u, _ in data)
    assert max(bins.values()) <= 2
    return data


def wt(w, tilt):
    # Weights multiplied by 10 per digit. A tilted digit has q=2/3.
    return prod(((12, 4) if tilt >> i & 1 else (10, 5))[abs(x)]
                for i, x in enumerate(w))


def g(s, a, b, h, tilt, restrict=True):
    return sum(wt(w, tilt) for d, u, w in words(h)
               if (not restrict or (d + a) % 2)
               and (s * (d + a) - u + b) % (1 << h) == 0)


def split_odd(s, a, b, h, k, tilt):
    # Equation (6) via exact roots in a finite field
    q = 1 << (h - k)
    z = pow(3, (P - 1) // q, P)
    roots = [pow(z, i, P) for i in range(q)]
    assert roots[q // 2] == P - 1
    terms = [(wt(w, 0), (s * (d + a) - u + b) >> k) for d, u, w in words(k)
             if (d + a) % 2 and not (s * (d + a) - u + b) % (1 << k)]
    value = 0
    for j in range(1, q, 2):
        term = sum(m * roots[j * v % q] for m, v in terms)
        for i in range(k, h):
            r = j * (s - i) * (1 << (i - k))
            u, v = (12, 4) if tilt >> i & 1 else (10, 5)
            term = term * (u + v * (roots[r % q] + roots[-r % q])) % P
        value += term
    return value * pow(q, -1, P) % P


def by_valuation(s, a, b, h):
    ans = 0
    for k in range(h + 1):
        for d, u, w in words(k):
            if (d + a) % (1 << k) or (b - u) % (1 << k):
                continue
            if k == h:
                ans += wt(w, 0)
            else:
                v, r = (d + a) >> k, (b - u) >> k
                ans += wt(w, 0) * g(s - k, v, r + k * v, h - k, 0)
    return ans


def affine():
    tested = 0
    for h in range(2, 10):
        for i in range(40):
            k = rng.randrange(1, h)
            a = (0, 1, -1, -(1 << 59) + 13, rng.randrange(-1000, 1000))[i % 5]
            s = rng.randrange(-2000, 2000)
            b = rng.randrange(-1000, 1000) if i % 4 else 0
            tilt = rng.randrange(1 << (h - k)) << k
            actual = g(s, a, b, h, tilt) - 10 * g(s, a, b, h - 1, tilt)
            assert split_odd(s, a, b, h, k, tilt) == actual % P
            assert g(s, a, b, h, 0, False) == by_valuation(s, a, b, h)
            tested += 1
    print("Affine increments, including tilt, and valuation partitions", tested)
    print("Distinct signed (D, W) up to length 9", sum(len(words(h)) for h in range(10)))


def kernels():
    tests = 0
    for h in range(1, 10):
        q = 1 << h
        for a in range(-18, 24):
            s = q + a
            hist = [1]
            for u in range(s - h + 1, s + 1):
                m = 2 * len(hist)
                fresh = [0] * m
                for k, v in enumerate(hist):
                    fresh[2 * k] += 2 * v
                    fresh[(2 * k + u) % m] += v
                    fresh[(2 * k - u) % m] += v
                if m == q:
                    expected = fresh[0] - 2 * hist[0]
                    assert expected == (2 * hist[u // 2 % len(hist)] if u % 2 == 0 else 0)
                    assert expected * 5**h == g(s, 0, 0, h, 0)
                hist = fresh
            direct = [0] * q
            pairs = Counter()
            for d, u, w in words(h):
                v = s * d - u
                direct[v % q] += 1 << w.count(0)
                if s > 0:
                    pairs[v] += 1
            if pairs:
                assert max(pairs.values()) <= 1 + 2 * h * q // s
            assert hist == direct
            tests += q
    print("Midpoint recursion and all entries of exact kernels", tests)


def common():
    pairs = success = 0
    for t in range(2, 21):
        h = 9
        bystep = [[x for x in range(t)]]
        for u in range(t + 1, t + h + 1):
            bystep = [[(2 * x + e) % u for x in row] for row in bystep for e in (0, 1)]
        for x in range(t):
            for y in range(x):
                pairs += 1
                count = sum(row[x] == row[y] for row in bystep)
                success += count > 0
                mass = Counter({(x, y): 1})
                for i in range(t + 1, t + h + 1):
                    nxt = Counter()
                    killed = 0
                    for (a, b), n in mass.items():
                        for e in (0, 1):
                            qa, u = divmod(2 * a + e, i)
                            qb, v = divmod(2 * b + e, i)
                            assert u - v == 2 * (a - b) - i * (qa - qb)
                            assert abs(u - v) < i
                            if u != v:
                                nxt[u, v] += n
                            else:
                                killed += n
                    assert killed == 2 * sum(n for (a, b), n in mass.items()
                                             if 2 * abs(a - b) == i)
                    mass = nxt
                assert (1 << h) - mass.total() == count
    print("Point pairs vs. complete common-input enumeration", pairs, "mergeable in 9", success)


if __name__ == "__main__":
    affine()
    kernels()
    common()
    print("OK")
