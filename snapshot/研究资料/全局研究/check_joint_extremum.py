"""Integer checks of repeated joint words and line reconstruction."""
from collections import Counter, defaultdict
from fractions import Fraction


def values(N, start, D, precision=160):
    # Compute the first D base-four digits by enclosing the distant terminal value.
    depth = precision // 2
    end = 2*N + depth + 2*D + 1
    r = [0]*(end+1)
    r[N] = start
    b = [0]*(end+1)
    for i in range(N+1, end+1):
        b[i] = int(2*r[i-1] > i)
        r[i] = 2*r[i-1] - i*b[i]
        assert 1 <= r[i] <= i+1
    data = {}
    Q = 1 << precision
    lo, hi, x = 0, 4*(end+2)*Q, 0
    for m in range(end-1, N-1, -1):
        part = b[m+1]*(4*r[m]-m-3)*Q
        lo, hi = (lo+part)//4, (hi+part+3)//4
        x = (x+b[m+1]*Q)//2
        if m < 2*N:
            assert hi-lo <= 4
            assert (lo >> (precision-2*D)) == (hi >> (precision-2*D))
            data[m] = (x, lo, r[m])
    return data


def independent_line(N, line, intercept, D, precision):
    """Choose the initial residual afresh at each tested layer on a fixed line."""
    p, q = line.as_integer_ratio()
    Q = 1 << precision
    out = {}
    for m in range(N + (-N) % q, N + 4096, q):
        r = m*p//q + intercept
        val, x, s = r, 0, 0
        for h in range(1, precision//2 + 1):
            b = int(2*val > m+h)
            s = 4*s + b*(4*val-m-h-2)
            x = 2*x + b
            val = 2*val - b*(m+h)
        assert (s >> (precision-2*D)) == ((s+4*(m+precision+2)) >> (precision-2*D))
        out[m] = (x << (precision//2), s, r)
    return out


def scan(n, start, counts, precision=160, testline=None):
    N = 1 << n
    l = (n+1)//2
    D = (n+1)//2 + 1
    Qx = 1 << precision
    data = (values(N, start, D, precision) if testline is None else
            independent_line(N, testline, start, D, precision))
    groups = {}
    coeff = defaultdict(list)
    for m in sorted(data):
        x, s, r = data[m]
        key = (x >> (precision-2*D), (s % Qx) >> (precision-2*D))
        i = groups.setdefault(key, m)
        if i == m:
            continue
        y, t, z = data[i]
        u, v, w = m-i, r-z, s//Qx-t//Qx
        counts["matches"] += 1
        assert v*v == u*w
        line = Fraction(v, u)
        p, q = line.as_integer_ratio()
        if testline is not None:
            assert line == testline
        assert 0 <= p <= q and u % (q*q) == 0
        # Allow error < 2^(-precision/2) for independent starts.
        error = x*q-p*Qx
        assert max(0, abs(error)-(q << (precision//2)))**2 * u * (1 << (2*D)) <= (q*Qx)**2
        a = (q-1).bit_length()
        j = max(0, (abs(error)*N//q).bit_length()-1-precision)
        B = 1 << j
        if j:
            assert (abs(error)-(q << (precision//2)))*N >= B*q*Qx
        assert (abs(error)+(q << (precision//2)))*N < 2*B*q*Qx
        assert a <= l and j <= l and (1 << (a+j))**2 <= 4*N
        V = 2*p*q*r-p*p*m
        I = q*r-p*m
        assert (V+p*p*m) % q == 0
        assert V-p*p*m == 2*p*I
        prefix = (x >> (precision-2*a), s % Qx >> (precision-2*a))
        tail = ((x >> (precision-2*l)) % B, (s >> (precision-2*l)) % (B*B))
        coeff[a, j, prefix, tail, line, V % (q*q), I].append(m)
        counts["q>1"] += q > 1
        counts["j>0"] += j > 0
    for (a, j, prefix, tail, line, rem, I), pts in coeff.items():
        q = line.denominator
        assert all((m-pts[0]) % (q*q) == 0 for m in pts)
        counts["same_line_class_pairs"] += len(pts)*(len(pts)-1)//2
        counts["max_q"] = max(counts["max_q"], q)


if __name__ == "__main__":
    c = Counter()
    for n in range(6, 15):
        N = 1 << n
        for start in [1, 2, N//5, N//3, N//2+1, 3*N//4, N]:
            scan(n, start, c)
    print("one orbit per run", sorted(c.items()))
    c = Counter()
    for line in [Fraction(1, 3), Fraction(3, 5), Fraction(4, 17)]:
        for intercept in [5, 32, 89]:
            scan(24, intercept, c, testline=line)
    print("separate starts on a line", sorted(c.items()))
    assert all(c[k] for k in ["matches", "q>1", "j>0", "same_line_class_pairs"])
