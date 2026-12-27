"""Exact arithmetic checks for 奇分母的短轨道.md. No claim about limits."""
from collections import Counter
from functools import lru_cache
from math import gcd, comb, prod
from random import Random
import sys

rng = Random(231223)
cnt = Counter()


@lru_cache(None)
def divisors(q):
    lo = [i for i in range(1, int(q**0.5) + 1) if q % i == 0]
    return lo + [q // i for i in reversed(lo) if i*i != q]


@lru_cache(None)
def ord2(q):
    if q == 1:
        return 1
    if q > 10000:
        phi, u = q, q
        for p in divisors(q)[1:]:
            if u % p == 0:
                phi -= phi // p
                while u % p == 0:
                    u //= p
            if u == 1:
                break
        return next(j for j in divisors(phi) if pow(2,j,q) == 1)
    a = 2
    j = 1
    while a != 1:
        a = 2*a % q
        j += 1
    return j


def check(q, ell, r, e=None):
    # e = 1/(2 gamma) in an auxiliary finite test, or arbitrary r if e=None.
    def block(s):
        return gcd(q, pow(pow(2, s, q)-1, ell, q))

    b = block(r)
    Q = q // b
    G = pow(2, r, q)-1
    assert b % gcd(G, Q)**ell == 0
    cnt['factorizations'] += 1
    cnt['b and Q overlap'] += gcd(b, Q) > 1
    cnt['mixed coprime and ramified in Q'] += 1 < gcd(Q, G) < Q
    for d in divisors(Q):
        k = ord2(d)
        s = k // gcd(k, r)
        u = block(r*s)
        assert u % b == 0 and u//b >= d//gcd(d, G)
        if e is not None:
            assert u//b <= s**e
        cnt['divisor comparisons'] += 1

    # Check binomial representation and both torus coordinates.
    R = r * ord2(Q)
    V = pow(2, R, q) - 1
    assert pow(V, ell+1, q) == 0
    p = rng.randrange(1, q)
    while gcd(p, q) != 1:
        p = rng.randrange(1, q)
    v = rng.randrange(q)
    j, n = rng.randrange(3*q), rng.randrange(1, 4*q)
    poly = sum(comb(n, i)*pow(V, i, q) for i in range(ell+1))
    t = j + R*n
    for coeff in (p, v - t*p):
        assert (coeff*pow(2, j, q)*poly - coeff*pow(2, t, q)) % q == 0
        cnt['polynomial coordinates'] += 1

    # Use small positive shifts, with occasional repeated odd factors.
    hs = [rng.choice([1, 2, 3, 5, 7, 9, 15, 25, 27]) for _ in range(ell+1)]
    Ds = [pow(2, h*r, q) - 1 for h in hs]
    D = prod(Ds)
    Dm = [prod(Ds[:i]+Ds[i+1:]) for i in range(len(hs))]
    assert D % b == 0 and all(x % b == 0 for x in Dm)
    bd = gcd(G, Q)*prod(hs)*prod(block(r*h)//b for h in hs)
    assert bd % gcd(D//b, Q) == 0
    if e is not None:
        assert gcd(D//b, Q) <= gcd(Q,G)*prod(hs)**(e+1)
    cnt['gcd after division'] += 1

    for a,c in ((-3,0), (0,5), (15,-7)):
        j0 = rng.randrange(r)
        A, B = a*p+c*v, -c*p
        aa, bb = (A+B*j0)*pow(2,j0,q), B*r*pow(2,j0,q)
        a2 = (aa*D+bb*sum(h*(x+1)*y for h,x,y in zip(hs,Ds,Dm)))//b
        b2 = bb*D//b
        if c:
            assert gcd(b2,Q) <= abs(c)*r*gcd(D//b,Q)
        else:
            assert b2 == 0 and gcd(a2,Q) <= abs(a)*gcd(D//b,Q)
        # Direct differences of the original scalar sequence on the progression.
        length = sum(hs)+1
        vals = [((A+B*k)*pow(2,k,q)) % q
                for k in (j0+r*(n+i) for i in range(length))]
        for h in hs:
            vals = [(x-y)%q for x,y in zip(vals[h:],vals)]
        assert vals == [b*((a2+b2*n)*pow(2,r*n,Q) % Q)]
        cnt['full differences in original modulus'] += 1


def best(q, ell, e):
    # Maximize block(t)/t**e without real powers.
    r, bestb = 1, 1
    for t in range(2, q+1):
        if t**e*bestb > q*r**e:
            break
        b = gcd(q, pow(pow(2,t,q)-1,ell,q))
        if b*r**e > bestb*t**e:
            r, bestb = t, b
    cnt['maximizers'] += 1
    cnt['nontrivial maximizing step'] += r > 1
    return r


def main(limit):
    for q in range(3, limit+1, 2):
        for ell in range(1,7):
            e = rng.choice((2,3,4,6))
            check(q,ell,best(q,ell,e),e)
            check(q,ell,rng.randrange(1,80))
    for p in (3,5,7,11,13):
        for a in range(2,7):
            q = 15*p**a
            for ell in (2,3,4,5,7,9):
                for r in ((p-1), (p-1)*p, (p-1)*p*p):
                    check(q,ell,r)
    print('odd q through',limit,'plus selected prime powers times 15')
    for key, val in cnt.items():
        print(key, val)
    print('PASS: exact identities and finite inequalities only')


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2501)
