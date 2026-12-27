"""Exact pair counts, phase identities and derivative checks used in the long-color note."""
from collections import defaultdict, Counter
from cmath import exp, pi
from math import isqrt, prod, cos
from random import Random

rng = Random(5403)


def wn(x):
    return sum(i << i for i in range(x.bit_length()) if (x >> i) & 1)


def check_row(t, j):
    s, q = t+j, 1 << j
    g = (j-1)//2
    k = j-g
    p, r = 1 << k, 1 << g
    f = [s*x-wn(x) for x in range(q)]
    e = [exp(2j*pi*a/q) for a in range(q)]
    formal = defaultdict(list)
    low = defaultdict(list)
    for x, fx in enumerate(f):
        formal[-fx % q].append(x)
        if x < p:
            low[-fx % p].append(x)
    pairs = [(x, y) for vs in formal.values() for x in vs for y in vs if (x ^ y) & 1]
    lpairs = [(x, y) for vs in low.values() for x in vs for y in vs if (x ^ y) & 1]
    real = defaultdict(list)
    points, prev, xs = [], [], []
    for i in range(1, t+1):
        z, x = i, 0
        for c in range(t+1, s+1):
            u = z
            bit, z = divmod(2*z, c)
            x = 2*x+bit
        assert q*i == f[x]+z and (not xs or x >= xs[-1])
        prev.append(u)
        xs.append(x)
        points.append(z)
        real[z].append(x)
    mismatches = 0
    for z in range(s):
        vals = formal[z % q]
        assert set(real[z]) <= set(vals)
        mismatches += len(vals) != len(real[z])
    assert mismatches <= j+1
    a, b = [[rng.randint(-4,4)/4 for _ in range(r)] for __ in range(2)]
    actual = sum(a[x//p]*b[y//p] for vs in real.values() for x in vs for y in vs if (x^y)&1)
    brute = sum(a[xs[u]//p]*b[xs[v]//p] for u in range(t) for v in range(t)
                if points[u] == points[v] and prev[u] != prev[v])
    assert actual == brute
    count = Counter(z % q for z in range(s))
    full = sum(a[x//p]*b[y//p]*count[-f[x] % q] for x,y in pairs)
    assert abs(full-actual) <= mismatches * max(len(v) for v in formal.values())**2
    w = [(s-k)*x-wn(x) for x in range(r)]
    for h in (0, 1, -3, 4):
        direct = sum(a[x//p]*b[y//p]*e[h*f[x] % q] for x,y in pairs)/q
        out = 0j
        for l in range(r):
            low_sum = sum(e[(l*(f[u]-f[v])+h*f[u]) % q] for u,v in lpairs)/p
            bound = sum(prod(abs(cos(pi*((h*(s-i) << i) % q)/q))
                             for i in range(1,k) if not ((u^v)>>i)&1)
                        for u,v in lpairs)/p
            assert abs(low_sum) <= bound+1e-9
            out += low_sum*(sum(a[x]*e[(p*(l+h)*w[x]) % q] for x in range(r))/r
                           )*(sum(b[x]*e[(-p*l*w[x]) % q] for x in range(r))/r)
        assert abs(out-direct) < 1e-9
    R = max(1, isqrt(q//j))
    dist = lambda x: min(x % q, (-x) % q)
    m = min(range(1, R+1), key=lambda a: dist(a*s))
    assert R*dist(m*s) <= q
    ph = [-m*z % q for z in points]
    var = sum(dist(v-u) for u,v in zip(ph,ph[1:]))
    assert R*var <= q*q + R*m*wn(q-1)
    cutoff = sorted(ph)[t//2]
    colors = [a < cutoff for a in ph]
    assert all(len({colors[(f[x]+z)//q-1] for x in vs}) == 1
               for z,vs in real.items() if vs)
    return len(pairs), mismatches, sum(colors), sum(u != v for u,v in zip(colors,colors[1:]))


def check_orthogonality():
    checks = 0
    for g in range(2, 9):
        for mask in range(1 << g):
            bits = [i for i in range(g) if mask>>i&1]
            h = 2*rng.randrange(40)+1
            shift = [rng.random() for _ in range(g)]
            tot = sum(prod(cos(pi*(h*w/(1 << (g-i))+shift[i]))**2
                           for i in bits) for w in range(1 << g))
            assert abs(tot-2**(g-len(bits))) < 1e-8
            checks += 1
    print("cosine product checks", checks)


def check_fraction():
    checks = 0
    for v in range(5, 13):
        D, h = 1 << v, v//2
        for _ in range(40):
            A, p, q, w = 2*rng.randrange(D)+1, 2*rng.randrange(D)+1, rng.randrange(1,D)*2, rng.randrange(D)
            H = (2*rng.randrange(10)+1) << h
            a = -(p*A+q*w)
            u = lambda j: (w-p*j)*pow(A+q*j, -1, D)
            F = lambda j: a*pow((A+q*j)*(A+q*(j+H)), -1, D)
            for _ in range(20):
                x, y = rng.randrange(D), rng.randrange(D)
                assert (u(x+H)-u(x)-H*F(x)) % D == 0
                z = y << (v-h)
                assert (F(x+z)-F(x)+2*a*q*z*pow(A+q*x, -3, D)) % D == 0
                checks += 1
    print("fraction checks", checks)


if __name__ == "__main__":
    check_fraction()
    check_orthogonality()
    print("j rows formal_pairs boundary_exceptions final_t median_size changes")
    for j in range(4, 14):
        rows = [2**(j//2)+rng.randrange(40) for _ in range(10)]
        rows += [2**min(j, 10)-3]
        stats = [check_row(t, j) for t in rows]
        print(j, len(rows), sum(v[0] for v in stats), sum(v[1] for v in stats), rows[-1], *stats[-1][-2:])
