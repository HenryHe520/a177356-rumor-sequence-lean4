"""Integer checks for the two manuscripts on typical terminal layers.

The bounds in the papers are asymptotic. These tests address exact identities,
the bookkeeping behind their estimates, and small cases only.
"""
from collections import Counter
import numpy as np

H = 9
X = [np.arange(1 << j, dtype=np.int64) for j in range(H + 1)]
W = [np.array([sum(i * (int(x) & (1 << i)) for i in range(j)) for x in X[j]],
              dtype=np.int64) for j in range(H + 1)]
F = [(x[:, None] * x[None, :] - W[j]) % len(x) for j, x in enumerate(X)]
P, Z, f, G, L, V, M = [], [], [], [], [], [], []
counts = Counter()


def direct_tables():
    for j, x in enumerate(X):
        n = len(x)
        p = np.array([np.bincount(row, minlength=n) for row in F[j]])
        z = p[x[:, None], F[j]]
        opp = np.zeros_like(z)
        for s in x:
            for bit in [0, 1]:
                nb = np.bincount(F[j][s, bit::2], minlength=n)
                opp[s, 1-bit::2] = nb[F[j][s, 1-bit::2]]
        P.append(p)
        Z.append(z)
        f.append(opp)
        G.append(opp.sum(1))  # scaled by n
        L.append(z.sum(1))    # scaled by n
        M.append(int(p.max()))
        V.append(L[j] - 2 * np.tile(L[j - 1], 2) if j else None)
        assert np.array_equal(L[j], (p * p).sum(1))
        assert 2 * L[j].sum() == n * n * (2 + j)
        if not j:
            continue
        assert 2 * G[j].sum() == n * n
        if j > 1:
            assert np.array_equal(G[j].reshape(2, -1).sum(0), 4 * G[j-1])
        zz = np.ones_like(z)
        for i in range(j):
            zz += f[j-i][((x-i) % (n >> i))[:, None], (x >> i)[None, :]]
        assert np.array_equal(z, zz)
        counts['word_decomposition'] += n * n
        for a in range(1, j+1):
            m = 1 << a
            assert np.array_equal(V[j].reshape(-1, m).sum(0),
                                  (n // m)**2 * V[a][(X[a]-j+a) % m])
            counts['variance_conditionals'] += m
        print('h=%d maxP=%d D=[%d,%d] sumD=%d' %
              (j, M[j], (p>0).sum(1).min(), (p>0).sum(1).max(), (p>0).sum()))


def carry_masses():
    for a in range(1, H+1):
        n = 1 << a
        c = Counter()
        powers = {}
        inv = {d: pow(d, -1, n) for d in range(1, n, 2)}
        for x in range(n):
            for y in range(1-(x&1), n, 2):
                d = (x-y) % n
                s = int(W[a][x]-W[a][y]) * inv[d] % n
                assert F[a][s, x] == F[a][s, y]
                carry, w = 0, int(W[a][d])
                for i in range(a-1):
                    carry = (((d >> i) & 1) + ((y >> i) & 1) + carry) >> 1
                    w += carry << (i+1)
                assert (s*d - w) % n == 0
                c[s, d] += 1
                size = 2 << ((a-1) - ((x^y) & (n//2-1)).bit_count())
                assert powers.setdefault((s, d), size) == size
        assert c == powers
        assert sum(int(v)**2 for v in c.values()) == n * (2 if a == 1 else 4*3**(a-2))
        counts['carry_pairs'] += sum(c.values())
        counts['carry_classes'] += len(c)


def project():
    for t in range(2, H+1):
        n = 1 << t
        delta = f[t] - np.tile(f[t-1], (2, 2))
        for a in range(1, t//2+1):
            b, m, p = t-a, 1 << a, 1 << (t-a)
            for s0 in range(p):
                sigma = (s0-a) % p
                r = P[b][sigma] - np.tile(P[b-1][sigma % (p//2)], 2)
                u, v = np.nonzero((F[a][s0 % m, :, None] == F[a][s0 % m, None, :])
                                  & ((X[a][:, None]^X[a][None, :]) & 1).astype(bool))
                ds = u-v
                hist = np.bincount(ds % m, minlength=m)
                d0 = (s0*ds - W[a][u] + W[a][v]) // m
                norm2 = 0
                for e in range(m):
                    s = s0 + p*e
                    d = d0 + (p//m)*e*ds
                    # H scaled by m
                    h = r[(X[b][None, :] + d[:, None]) % p].sum(0)
                    norm2 += int(h @ h)
                    direct = delta[s].reshape(-1, m).sum(1)
                    assert np.array_equal(h[F[b][sigma]], direct)
                    counts['projection_points'] += p
                assert norm2 <= m * int(V[b][sigma]) * int(hist @ hist)
                counts['orthogonality_bounds'] += 1


def exchange():
    for j in range(2, H+1):
        n = 1 << j
        for d in range(1, j):
            m = M[d]
            y = Z[j-d][((X[j]-d) % (n >> d))[:, None], (X[j] >> d)[None, :]]
            own = Z[j]-f[j]
            # For each group of equal image, cut by the low d digits.
            for s in X[j]:
                key = F[j][s]*(1 << d) + X[j] % (1 << d)
                assert np.array_equal(y[s], np.bincount(key)[key])
            for cap in (1, 2, 3, 4, 6, 8, 12):
                lhs = (f[j] * (f[j]>cap)).sum(1)
                assert np.array_equal(lhs, (f[j] * (own>cap)).sum(1))
                assert np.all(lhs <= 2 * (f[j] * (2*m*y>cap)).sum(1))
                counts['branch_exchange_bounds'] += n


def period_and_blocks():
    for j in range(1, H+1):
        n = 1 << j
        a = np.zeros(n, dtype=np.int64)
        for u in range(1, j+1):
            diff = G[u] - (2*np.tile(G[u-1], 2) if u>1 else 1)
            for i in range(j+1-u):
                a += (n >> u) * diff[(X[j]-i) % (1 << u)]
        assert np.array_equal(a, L[j] - n * (2+j)//2)
        counts['period_terms'] += n
        for k in range(1, j+1):
            for i in range(j-k+1):
                loc = (X[j] >> i) % (1 << k)
                for s in X[j]:
                    sp = (s-i) % (1 << k)
                    low = X[j] % (1 << i)
                    fcut = F[j][s, low] + (F[k][sp, loc] << i)
                    assert np.all((fcut - F[j][s]) % (1 << (i+k)) == 0)
                    counts['block_carry_words'] += n
                    for cut in (2, 3, 5):
                        keep = Z[k][sp, loc] >= cut
                        assert cut * len(np.unique(F[j][s, keep])) <= n
                        counts['block_support_bounds'] += 1


def endpoints():
    for a in range(1, H//2+1):
        n = 1 << a
        m = n*n
        odds = X[a][1::2]
        inv = np.array([pow(int(u), -1, m) for u in X[2*a][1::2]])
        word = odds[:, None] + n*X[a][None, :]
        for r in range(m):
            exact = (W[2*a][1::2]-r)*inv % m
            low = (W[a][1::2] - r)*inv[:n//2] % n
            for j in range(1, a+1):
                freq = np.bincount(low % (1 << j))
                assert int(freq.max()) <= M[j]*(n >> j)
                counts['tilted_prefix_bounds'] += 1
            c = (low*odds - W[a][1::2] + r) // n
            upper = -(F[a][(low-a) % n] + c[:, None])*inv[:n//2, None] % n
            assert np.array_equal(low[:, None] + n*upper, exact[word//2])
            for i, s in enumerate(low):
                assert len(set(upper[i])) == np.sum(P[a][(s-a) % n]>0)
            counts['terminal_pairs'] += m//2
            counts['terminal_support_equalities'] += n//2


if __name__ == '__main__':
    direct_tables()
    carry_masses()
    project()
    exchange()
    period_and_blocks()
    endpoints()
    for name, number in sorted(counts.items()):
        print(name, int(number))
    print('all integer checks passed')
