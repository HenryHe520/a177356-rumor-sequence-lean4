"""Exact integer checks of the displacement, the sign of the inverse and the strip."""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random


def rho(num, h):
    return sum(i << (h-i) for i in range(1, h+1) if (num >> (h-i)) & 1)


def verify(n, v, ell, q, p, r, k0, i, extra, offset, stats):
    K, Q, R = 1 << n, 1 << v, 1 << ell
    a = pow(p, -1, q)
    h = n+v+ell+extra
    P = 1 << h
    y = (p*P + offset)//q
    assert 0 < y < P and abs(q*y-p*P) * K <= P
    k = k0+r
    assert k0 % q == 0 and K <= k < 2*K
    z = (-(k+i)*y-rho(y, h)) % P
    Z, t = divmod(Q*z, P)
    c = q*((k0+i)*y+rho(y, h))
    B = q*(q*y-p*P)
    j, rem = divmod(q*z+c+B*r//q, P)
    assert rem == 0 and (j+r*p) % q == 0
    assert (-a*j) % q == r and abs(B) <= P
    y0 = y >> extra
    cs = q*((k0+i)*y0+rho(y0, h-extra)) << extra
    bs = q*(q*(y0 << extra)-p*P)
    assert R*abs(c-cs) <= 12*P and R*abs(B-bs) <= 4*P
    t0 = (t*R//P) * (P//R)
    f, U = divmod(q*Z*(P//Q)+cs, P)
    V = (-a*Z*q*(P//Q)-a*cs) % (q*P)
    d = j-f
    e, rem = divmod(V+a*(U-d*P)-r*P, q*P)
    assert rem == 0
    assert abs(d) <= 17 and abs(e) <= 20
    strip = (q*P+bs*a)*(U-d*P)+bs*(V-e*q*P)+(q*q*t0*P)//Q
    assert strip == (cs-c)*q*P+(bs-B)*r*P+q*q*(t0-t)*P//Q
    assert abs(strip)*R <= 18*q*P*P
    assert 2*max(abs(q*P+bs*a), abs(bs*q)) >= q*P
    stats["samples"] += 1
    stats["positive_error" if q*y>p*P else "nonpositive_error"] += 1
    stats["dyadic_q"] += q == Q
    stats["d_min"] = min(stats["d_min"], d)
    stats["d_max"] = max(stats["d_max"], d)
    stats["e_min"] = min(stats["e_min"], e)
    stats["e_max"] = max(stats["e_max"], e)
    stats["max_strip_times_R"] = max(stats["max_strip_times_R"],
                                       Fraction(abs(strip)*R, q*P*P))
    for h1, h2 in ((1, -1), (-1, 2), (R-1, -R), (-R, 1)):
        l = h1*q+h2*a
        if abs(h2) < q:
            assert l != 0 and (l*p-h2) % q == 0
            dist = min((l*y) % P, (-l*y) % P)
            assert dist*Q <= 5*R*P
            stats["short_relations"] += 1


if __name__ == "__main__":
    rng = Random(522913)
    stats = Counter()
    for _ in range(40000):
        n = rng.randint(6, 37)
        v = rng.randint(3, n)
        K, Q = 1 << n, 1 << v
        q = rng.randint(Q, min(2*Q-1, K))
        while True:
            p = rng.randrange(1, q)
            if gcd(p, q) == 1:
                break
        k = rng.randrange(K, 2*K)
        ell = rng.randint(1, min(v-1, 9))
        extra = rng.randint(2, 19)
        bound = 1 << (v+ell+extra)
        verify(n, v, ell, q, p, k % q, k-k % q, rng.randint(0, K//2),
               extra, rng.randint(-bound+q, bound), stats)
    print(sorted(stats.items()))
