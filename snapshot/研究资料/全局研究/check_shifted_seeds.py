"""Finite tests for two preceding and one independent window of shifted starts."""
from math import gcd
import numpy as np


def power(f, s):
    if s == 1:
        return abs(f.mean())**2
    if s == 2:
        return np.sum(abs(np.fft.fft(f) / f.size)**4)
    return np.mean([power(np.conj(f) * np.roll(f, -d), s - 1)
                    for d in range(f.size)])


def norm_test():
    rng = np.random.default_rng(177356)
    num = 0
    for P in [4, 8, 16]:
        for a in [(0, 1), (5, 1), (0, 1, 3), (5, 3, 8), (2, 4, 6), (1, 9, 17)]:
            d = len(a) - 1
            for _ in range(12):
                f = np.exp(2j * np.pi * rng.random((len(a), P)))
                e = rng.integers(0, 2, size=len(a))
                lhs = np.mean([
                    power(np.prod([np.roll(f[i], -int(e[i]) - v * z)
                                   for i, v in enumerate(a)], axis=0), 2)
                    for z in range(P)
                ]) ** (1 << d)
                rhs = power(f[0], 2+d)
                for v in a[1:]:
                    rhs *= gcd(P, abs(v-a[0]))
                assert lhs <= rhs + 1e-10, (a, P, lhs, rhs)
                num += 1
    print("Cauchy and cyclic group including even spacings:", num)


def check_prefix():
    checks = 0
    for n in [8, 9, 11, 14]:
        N = 1 << n
        ell = n.bit_length() + 1
        L = 1 << ell
        for y in [1, 2, 5, N//2+1, N]:
            w = y.bit_length()-1
            d = 2*n-ell-w
            T = np.arange(N, 2*N, dtype=np.int64)
            z = np.full_like(T, y)
            A = np.zeros_like(T)
            D = np.zeros_like(T)
            for j in range(1, d+1):
                b = (2*z-1) // (T+j)
                A = 2*A+b
                D = 2*D+j*b
                z = 2*z-b*(T+j)
            assert np.all((y << d) == (T*A+D+z))
            for row in A.reshape(-1, L):
                runs = np.concatenate(([row[0]], row[1:][np.diff(row) != 0]))
                assert len(runs) == len(set(runs))
            for delta in [1, 2, 5, L//2]:
                ok = ((T[:-delta]//L == T[delta:]//L)
                      & (A[:-delta] == A[delta:]))
                assert np.all(D[delta:][ok] == D[:-delta][ok])
                assert np.all((z[:-delta] - z[delta:])[ok] == delta*A[:-delta][ok])
                checks += int(ok.sum())
    print('Common prefix integers:', checks)


def stats(n, y, lag):
    N = 1 << n
    T = np.arange(N, 2*N+2*lag, dtype=np.int64)
    z = np.full_like(T, y)
    w = y.bit_length()-1
    slots = [(d*n+n//2-w) for d in [1, 2, 3]]
    first = []
    second = []
    b = min(5, n//4)
    triple = []
    def near(x):
        return np.mean(np.abs(x-np.rint(x)) <= 1/32)
    for j in range(1, max(slots)+b+1):
        z = (2*z) % (T+j)
        if j in slots:
            x = z / (T+j)
            stride = 2 if lag == 2 else 1
            v0, v1, v2 = [x[u:u+N:stride] for u in (0, lag, 2*lag)]
            first.append(near(v0-v1))
            second.append(near(v0-2*v1+v2))
            rem = z.copy()
            words = np.zeros_like(T)
            for k in range(1, b+1):
                v = 2*rem
                words = 2*words + (v >= (T+j+k))
                rem = v % (T+j+k)
            u0, u1, u2 = [words[u:u+N:stride] for u in (0, lag, 2*lag)]
            e = (u0-2*u1+u2) % (1 << b)
            triple.append(np.mean(np.minimum(e, (1 << b)-e) <= 2))
    print(f'n={n:2d} y={y} lag={lag} b={b} D1 D2 words2',
          ' | '.join(' '.join(f'{float(x):.6f}' for x in row)
                     for row in [first, second, triple]))


if __name__ == "__main__":
    norm_test()
    check_prefix()
    print("D1 D2 use z/m at floors (1.5,2.5,3.5)n - w, distance <= 1/32")
    print("words2 uses actual following b quotient bits, cyclic distance <= 2")
    for n in [12, 16, 20]:
        for y, lag in [(1, 1), (2, 2)]:
            stats(n, y, lag)
