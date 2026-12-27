"""Integer checks for the two input intervals and the cutoff at a power of two."""
import numpy as np


def F(m, u):
    return sum((m - i) << i for i in range(u.bit_length()) if (u >> i) & 1)


def law(t, X, h):
    a = np.zeros((len(X), t), dtype=np.int64)
    a[np.arange(len(X)), X] = 1
    for i in range(t + 1, t + h + 1):
        b = np.empty((len(X), i), dtype=np.int64)
        b[:] = a[:, np.arange(i) // 2]
        b[:, :i-2] += a[:, np.arange(i, 2*i-2) // 2]
        a = b
    assert np.all(a.sum(axis=1) == 1 << h)
    return a


def early(t, x, b):
    a = x
    for k in range(1, b+1):
        m = t + k
        a *= 2
        if a >= m:
            a -= m
        elif a + (1 << k) > m:
            A = m - a
            r = b - k
            L = A << r
            u = t+b+2 - (2 << r)
            return k, A, [(0, (1 << b)-L), (u-L, u)]
    return 0, 0, [(a, a+(1 << b))]


def reverse(t, x, b, l):
    s = t+b+l
    S = early(t, x, b)[-1]
    a = np.zeros(s, dtype=np.int64)
    for y in range(s):
        d = (s+1-y).bit_length()-1
        for u in range(1 << l):
            if l >= d and ((u+1) % (1 << d) == 0):
                continue
            v = (F(s, u)+y) >> l
            a[y] += sum(c <= v < e for c, e in S)
    return a


def gap(A, k, j):
    if not k:
        return 0.
    def dist(p):
        p %= 1 << k
        return min(p, (1 << k)-p) / (1 << k)
    return min(dist(A << j), dist(2 << j)) / (1 << j)


def checks():
    nr = ni = tails = 0
    for s in range(65, 310, 9):
        b = s.bit_length()-4
        for l in range(b+1):
            t = s-b-l
            X = np.arange(t)
            first = law(t, X, b)
            full = law(t, X, b+l)
            for x in range(t):
                k, A, I = early(t, x, b)
                ni += 1
                tails += bool(k)
                if k:
                    a = [(u,F(t+k,u)) for u in range(1, 1 << k, 2)]
                    assert any(v == (x << k) + A for u, v in a)
                assert all(0 <= c < e <= t+b for c,e in I)
                assert sum(e-c for c,e in I) == 1 << b
                assert all(np.all(first[x,c:e] == 1) for c,e in I)
                if x in (0, t//3, t-1) or k and s % 3 == 2 and l in (0,b):
                    assert np.array_equal(full[x], reverse(t, x, b, l))
                    nr += 1
    print("early interval rows", ni, "split", tails, "full reverse rows", nr)


def all_starts():
    tests = cells = 0
    print("all starts: n j   scaled_maxTV  predicted_limit  max_abs_profile_error x_max")
    worst = 0.
    for n in range(6, 12):
        s = 1 << n
        v = (s + 1 - np.arange(s)).astype(np.float64)
        w = 1 - 2.**(-np.floor(np.log2(v)))
        w /= w.sum()
        for j in range(n-5):
            h = n+j
            t = s-h
            best = -1.
            diff = 0.
            pred = []
            for a in range(0, t, 128):
                X = np.arange(a, min(a+128,t))
                p = law(t, X, h) * (2.**-h)
                d = .5*np.abs(p-1./s).sum(axis=1)
                pr = []
                for x in X.tolist():
                    k, A, _ = early(t, x, n-3)
                    pr.append(gap(A, k, j))
                pred += pr
                diff = max(diff, np.max(np.abs(d-pr)))
                worst = max(worst, np.max(np.abs(p-w))/(2.**-h+s**-2))
                if max(d) > best:
                    best = max(d)
                    xb = a+np.argmax(d)
                tests += len(X)
                cells += p.size
            assert max(pred) == (0.25 if n%2 else 0.5) / (1<<j)
            assert diff <= 8*(j+3)/s
            print(n, j, f"{best*(1<<j):.9f}", max(pred)*(1<<j), f"{diff:.8f}", xb)
    print("rows", tests, "cells", cells, "max scaled pointwise error", round(worst, 8))
    assert worst < 10


def witnesses():
    print("large direct examples: n j x scaled_TV predicted")
    for n in [12, 13, 16, 17, 19, 20]:
        for j in (0, 3):
            s = 1 << n
            t, k = s-n-j, j+2
            u = 3 if n%4==2 else 1
            x, A = divmod(F(t+k, u), 1<<k)
            assert early(t, x, n-3)[:2] == (k, A)
            a = law(t, [x], n+j)[0]
            v = np.abs(a-(1 << j)).sum() / (2*s)
            target = .25 if n%2 else .5
            assert abs(v-target) < 8*(j+3)*(1<<j)/s
            print(n, j, x, f"{v:.10f}", target)


if __name__ == "__main__":
    checks()
    all_starts()
    witnesses()
