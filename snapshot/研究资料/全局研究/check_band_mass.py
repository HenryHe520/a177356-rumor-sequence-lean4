"""Check periodic collision averages, inverse legality and temporal overlaps."""
from collections import Counter
from functools import lru_cache
from math import lcm
from fractions import Fraction


@lru_cache(None)
def residue_counts(k, m):
    values = [0]
    for j in range(k):
        values += [v + ((m-j) << j) for v in values]
    return Counter(v % (1 << k) for v in values)


def period_test():
    cases = 0
    for p in range(1, 10):
        e = (p & -p).bit_length() - 1
        d = 2**p - 1
        for k in range(1, 9):
            if k <= e:
                continue
            period = lcm(p, 1 << k)
            rows = [[0]*p for _ in range(1 << k)]
            for y in range(1 << k):
                w = sum(i << i for i in range(k) if y >> i & 1)
                for s in range(period):
                    m = (s+k) % (1 << k)
                    rows[y][s % p] += residue_counts(k, m)[(m*y-w) % (1 << k)]
            for a in range(d):
                total = sum(rows[((a << i) % d << k)//d][i] for i in range(p))
                if e:
                    assert (total-period)*(1 << e) >= (k-e)*period
                else:
                    assert 2*total == (k+2)*period
                cases += 1
    print('periodic words', cases)


def reverse(m, z, k):
    row = [z]
    for _ in range(k):
        row = [(v+b*m)//2 for v in row for b in (0, 1)
               if (v+b*m) % 2 == 0 and 0 < (v+b*m)//2 < m-1]
        m -= 1
    return set(row)


def overlapping():
    dead = samples = mass = closures = shifts = 0
    for h in (64, 256):
        k = (h.bit_length()-1)//2
        n = 1 << (4*h+2)
        for p, d in [(1, 1), (2, 3), (3, 7), (4, 15), (2, 6), (1, 8)]:
            centers = [(a, d) for a in (0, 1)] if d == 1 else [(1, d)]
            for a, den in centers:
                counts = Counter()
                collisions = {}
                for t in range(n, n+27):
                    # A tiny drift of the center, 1/(8N) per step.
                    c = Fraction(a, den) + Fraction(t-n, 8*n) * (-1 if a == den else 1)
                    start = int(t*c)
                    for r in range(max(1, start-3), min(t, start+4)):
                        assert abs(Fraction(r, t) - c) <= Fraction(4, n)
                        end = r
                        for step in range(1, h+k):
                            end = 2*end % (t+step)
                        if end == 0:
                            dead += 1
                            continue
                        z = r
                        samples += 1
                        for i in range(1, h+k):
                            z = 2*z % (t+i)
                            assert z > 0
                            if i < 2*k:
                                continue
                            m = t+i
                            u = m-k
                            assert m+2-z >= (3 << k)
                            key = (u, z)
                            if key in collisions:
                                j, t0 = collisions[key]
                                assert (i-j) % p == 0 and t0 != t
                                shifts += 1
                            collisions[key] = i, t
                            actual = reverse(m, z, k)
                            assert len(actual) == residue_counts(k, m % (1<<k))[-z % (1<<k)]
                            for y in actual:
                                counts[u, y] += p
                            mass += len(actual)
                            closures += 1
                assert max(counts.values()) <= h+p
    print('died early', dead, 'samples', samples, 'inverse checks', closures, 'mass', mass, 'overlaps', shifts)


if __name__ == '__main__':
    period_test()
    overlapping()
