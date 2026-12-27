"""Exact tests of the two projected coordinates and the short block bounds."""
from fractions import Fraction as Q
from random import Random
from math import floor, gcd


def seg(x, k):
    return int(x * (1 << k))


def ctail(x):
    # Finite binary input.
    a, d = x.numerator, x.denominator
    assert d & (d-1) == 0
    # Sum of the remainders after removing successive leading bits.
    c = 0
    while a:
        d >>= 1
        a %= d
        c += a
    return Q(c, x.denominator)


def weight(u):
    return sum((j+1) << j for j in range(u.bit_length()) if (u >> j) & 1)


def main():
    rng = Random(1296)
    tests = neg = 0
    byblock = {}
    for trial in range(400):
        g = rng.choice([64, 67, 88, 128, 167, 256, 299])
        q = rng.randint(3, 80)
        p = rng.randrange(1,q)
        v = gcd(p,q)
        p, q = p//v, q//v
        l = Q(p,q)
        sign = rng.choice([-1, 1])
        K = sign * Q(rng.randint(300,599),100*g)
        R = l + K / (1<<g)
        L = g*K
        n = 2*g + 16
        x,y = [Q(rng.randrange(1<<n),1<<n) for _ in range(2)]
        z,w = [(a*(1<<g))%1 for a in (x,y)]
        a = R*x+y
        c = R*ctail(x)+ctail(y)
        P = l*z+w+K*x
        H = l*ctail(z)+ctail(w)+K*ctail(x)-L*x
        assert q*(P-(1<<g)*a) % 1 == 0
        assert q*(H-(1<<g)*(c-g*a)) % 1 == 0
        m = g.bit_length()-4
        # Recheck the block identities at four consecutive positions.
        for k in (m, m-1, 1, m):
            M = 1<<k
            X,U,V = [seg(s,k) for s in (x,z,w)]
            r, s, t = [M*v%1 for v in (x,z,w)]
            assert M*P == l*(U+s)+V+t+M*K*x
            F = M*(H-k*P)+l*weight(U)+weight(V)
            assert F == l*ctail(s)+ctail(t)+M*K*(ctail(x)-(g+k)*x)
            # Potential V and X live in intervals containing <=3 and <=2 digits.
            vlo = M*P-l*U-(1+l)-max(0,M*K)
            vhi = M*P-l*U-min(0,M*K)
            assert vlo <= V <= vhi and vhi-vlo < 3
            elo,ehi = min(0,M*K), 1+l+max(0,M*K)
            xlo,xhi = sorted(( (u-F)/((g+k)*K) for u in (elo,ehi)))
            assert floor(xlo) <= X <= floor(xhi)
            assert floor(xhi)-floor(xlo) < 2
            P2 = M*P-l*U-V-K*X
            H2 = F+K*weight(X)+L*X
            assert P2 == l*s+t+K*r
            assert H2 == l*ctail(s)+ctail(t)+K*ctail(r)-L*r
            tests += 1
            neg += int(K<0)
            byblock[k] = byblock.get(k, 0)+1
            x,z,w,P,H = r,s,t,P2,H2
    print("initial lifts",trial+1,"blocks",tests,"K<0",neg,"by length",sorted(byblock.items()))
    assert 6**100 < 2**259
    u = Q(1,5)-Q(259,1700)
    assert 2/u < 42 and Q(46,5)/u < 194 and 576**5 < 2**46
    print("coefficient and constant upper bounds",2/u,Q(46,5)/u)


if __name__ == "__main__":
    main()
