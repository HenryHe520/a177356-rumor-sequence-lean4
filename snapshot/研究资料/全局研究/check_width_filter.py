"""Integer tests for the split operator, integer histograms and the delayed kernel."""
from collections import Counter
from random import Random
from statistics import median

rng = Random(177356)


def split(v, j):
    out = Counter()
    for x, c in v.items():
        if c:
            q, r = divmod(2*x, j)
            if q:
                out[j] += c
            if r:
                out[r] += c
    return out


def ordinary(s, r, m):
    x = r
    bits = []
    for j in range(s+1, m+1):
        b, x = divmod(2*x, j)
        if b:
            bits.append(j)
    return x, bits


def random_inputs(s, r, m):
    v = [1]*r + [0]*(s-r)
    for j in range(s+1, m+1):
        w = [0]*j
        for y, c in enumerate(v):
            w[(2*y) % j] += c
            w[(2*y+1) % j] += c
        v = w
    v.append(0)
    return Counter({a: v[a-1] - v[a] for a in range(1, m+1) if v[a-1] != v[a]})


def test_hist():
    count = unit = 0
    for m in range(2, 30):
        D = {i: random_inputs(i, i, m) for i in range(1, m+1)}
        for s in range(1, m):
            cells = {ordinary(i, i, m)[0] for i in range(s+1, m+1)} - {0}
            assert cells == set().union(*(set(D[i]) for i in range(s+1, m+1)))
            for r in range(1, s+1):
                v = Counter({r: 1})
                for j in range(s+1, m+1):
                    v = split(v, j)
                H = random_inputs(s, r, m)
                assert H == v
                x, bits = ordinary(s, r, m)
                w = Counter({x: 1}) if x else Counter()
                for j in bits:
                    w.update(D[j])
                assert H == w
                b = sum(val for a, val in H.items() if a not in cells)
                assert b == int(x > 0 and x not in cells)
                unit += b
                count += 1
    print("integer profiles and units", count, unit)


def test_atom_counts():
    from bisect import bisect_left
    cells = [[0]]
    cuts = [[]]
    for j in range(1, 18):
        prev = cells[-1]
        cuts.append([2*x+j for x, end in zip(prev, prev[1:]+[1 << j])
                     if 2*x+j < 2*end])
        cells.append(sorted([2*x for x in prev]+cuts[j]))
    num = moved = 0
    for s in range(3, 17):
        for x in range(1, s+1):
            v = Counter({x: s})
            v[s] -= x
            for m in range(s+1, 18):
                val = sum(c for u, c in v.items() if 2*u > m)
                shift = 1 << (m-s)
                G = lambda k: bisect_left(cuts[m], k)
                assert val == s*G(x*shift) - x*G(s*shift)
                num += 1
                t = s-(s-1).bit_length()
                for start in cells[t]:
                    base = start << (m-t)
                    assert val == (s*(G(base+x*shift)-G(base))
                                   - x*(G(base+s*shift)-G(base)))
                    moved += 1
                v = split(v, m)
    print("strict jump count and translated subintervals", num, moved)


def test_recurrence():
    count = 0
    for _ in range(300):
        s = rng.randrange(4, 160)
        x = rng.randrange(1, s)
        v = Counter({x: s, s: -x})
        old = [(x, s), (s, -x)]
        for j in range(s+1, s+70):
            assert sum(k*c for k, c in v.items()) == 0
            gamma = sum(c for k,c in v.items() if 2*k >= j)
            g = sum(c for k,c in v.items() if 2*k > j)
            assert (j+1)*gamma == sum(((j+1)*int(2*k >= j)-k)*c for k,c in old)
            assert (j+1)*g == sum(((j+1)*int(2*k > j)-k)*c for k,c in old)
            old = [(2*k % j,c) for k,c in old] + [(j,gamma)]
            v = split(v, j)
            count += 1
    print("two threshold recurrences", count)


def test_frozen_kernel():
    tests = 0
    for n in (2048, 4096):
        N = 1 << n
        S = rng.randrange(N, 2*N-2*n**3)
        for _ in range(240):
            lag = rng.randrange(n - 40*(n.bit_length()-1), 2*n-100*(n.bit_length()-1))
            i = S + rng.randrange(n**3-lag)
            j = i + lag
            if lag < n:
                D = 1 << lag
                k = D
            else:
                D = N
                for t in range(i+n, j):
                    D = 2*D - (t if 2*D > t+2 else 0)
                    assert 1 < D < t+1
                k = pow(2, lag, S)
                if 2*k >= S:
                    k -= S
            assert 2*D != j+2
            a = D - (j+1 if 2*D > j+2 else 0)
            assert abs(a*S-k*(j+1))*n**40 <= (j+1)*S
            tests += 1
    print("large integer frozen coefficients", tests)


def sample_norms():
    for n in (16, 32, 64, 128):
        N = 1 << n
        results = [[] for _ in range(3)]
        for _ in range(64):
            s = rng.randrange(N, 2*N)
            x = rng.randrange(1,s)
            v = Counter({x:s, s:-x})
            for h in range(1, 13*n//4+1):
                v = split(v,s+h)
                if h % n == n//4 and h > n:
                    results[h//n-1].append(sum(map(abs,v.values()))/(s+x))
        print("n", n, "median absolute norm ratio at 1.25n,2.25n,3.25n",
              *(round(median(row), 6) for row in results))


if __name__ == "__main__":
    test_hist()
    test_atom_counts()
    test_recurrence()
    test_frozen_kernel()
    sample_norms()
