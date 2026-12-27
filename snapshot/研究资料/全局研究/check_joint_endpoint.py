"""Exact finite checks for the common denominator and endpoint arguments."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm, prod
from random import Random

rng = Random(177356)
checks = Counter()

def periods():
    for q in range(3, 280, 2):
        g = 2
        for step in range(1, q):
            if pow(2, step, q) == 1:
                break
        else:
            raise AssertionError
        for a in range(q):
            for b in range(0, q, max(q // 11, 1)):
                if gcd(a, b, q)**2 > q:
                    continue
                t = step * (q // gcd(b * step, q))
                # At this t both coordinates return (not necessarily the first return).
                assert not (pow(g, t, q) * (a + t*b) - a) % q
                assert not (pow(g, t, q) - 1) * b % q
                checks["return"] += 1
        for _ in range(20):
            g = pow(2, rng.randrange(1, q), q)
            a, b = rng.randrange(q), rng.randrange(q)
            if gcd(a, b, q)**2 > q:
                continue
            for t in range(1, q*q+1):
                x = pow(g,t,q)
                if ((x-1)*b) % q or (x*(a+t*b)-a) % q:
                    continue
                d = gcd(q, x-1)
                assert d**4 >= q and (x-1)**2 % (q//gcd(a,b,q)) == 0
                checks["first_period"] += 1
                break
            else:
                raise AssertionError

def differences():
    for _ in range(25000):
        g = 1 << rng.randrange(1, 8)
        hs = [rng.randrange(1,7) for _ in range(rng.randrange(2,7))]
        ds = [g**h-1 for h in hs]
        d = prod(ds)
        q = rng.randrange(1, 5000)*2+1
        c = gcd(q, (g-1)**(len(hs)-1))
        q1 = q//c
        a, b = rng.randrange(q), rng.randrange(q)
        m = sum(h*g**h*(d//dh) for h,dh in zip(hs,ds))
        assert not d%c and not m%c
        aa, bb = (a*d+b*m)//c, b*d//c
        assert (gcd(a,b,q1)*gcd(d//c,q1)**2) % gcd(aa,bb,q1) == 0
        n = rng.randrange(20)
        def diff(j,r):
            if not j:
                return (a+b*r)*g**r
            return diff(j-1,r+hs[j-1])-diff(j-1,r)
        assert diff(len(hs),n) == c*(aa+bb*n)*g**n
        checks["matrix"] += 1

def rho_left(p, q):
    assert 0 < p <= q
    terms, seen = [], {}
    while p not in seen:
        seen[p] = len(terms)
        terms.append(p)
        p = (2*p-1)%q + 1
    e = seen[p]
    l = len(terms)-e
    def group(xs):
        return sum(F(x,1<<j) for j,x in enumerate(xs))
    return (group(terms[:e])+group(terms[e:])*F(1<<l,(1<<l)-1)/(1<<e))/q

def arithmetic():
    for v in range(1, 247):
        v0, s = v, 0
        while v0 % 2 == 0:
            v0 //= 2
            s += 1
        l = 1
        while pow(2,l,v0) != 1%v0:
            l += 1
        for p in range(1, v+1):
            if gcd(p,v) != 1:
                continue
            h = v*rho_left(p,v)
            c,d = h.as_integer_ratio()
            assert (2**s*(2**l-1))%d == 0
            if v0 == 1:
                assert d == 1
            else:
                assert (d*l)%v0 == 0 and gcd(d,v0)>1
                u0 = p%v0
                assert (h-v0*rho_left(u0,v0)).denominator == 1
            for f in [1,2,3]:
                g = f*d
                assert gcd(g, f*c) == f
                if v0 > 1:
                    assert (v*g)%gcd(d,v0)**2 == 0
                checks["gcd"] += 1
            checks["slope"] += 1

def endpoint():
    # Binary expansions of rationals, excluding dyadics for x, y.
    records = []
    for q in range(3, 58,2):
        for k in range(1,q):
            alpha = F(k,q)
            records.append((alpha,rho_left(k,q)))
    records = list(set(records))
    table = dict(records)
    # Deduplicate coincidences of (rho(x)/x), which give (4) with w=0.
    by_ratio = {}
    for u, h in records:
        by_ratio.setdefault(h/u,[]).append(u)
    for items in by_ratio.values():
        for x in items:
            for z in items:
                if x >= z:
                    continue
                check_one(x,1-z,F(0),z/x)
    for x,h in records:
        for y,hy in records:
            w = 1-y-x
            if w <= 0 or w not in table:
                continue
            if table[w]+h+hy == 2:
                check_one(x,y,w,F(1))
    # Exact two-digit repeated blocks as further positive examples.
    for j in range(1,26):
        for v in (F(1,3), F(2,5), F(1,7)):
            x = v / (1 << j)
            check_one(x,1-x,F(0),F(1))

def check_one(x,y,w,lam):
    def rho(x):
        return rho_left(*x.as_integer_ratio()) if x else F(0)
    assert lam*x+y+w==1 and lam*rho(x)+rho(y)+rho(w)==2
    j=0
    while x < 1:
        assert lam*x+y+w==1
        x*=2
        y*=2
        w*=2
        j+=1
        if x>=1:
            assert y<1 and w<1
            x-=1
            break
        y%=1
        w%=1
    assert lam*x+y+w==2-lam and lam*rho(x)+rho(y)+rho(w)==2
    assert 31*lam<50
    if not w:
        assert 11*lam<17
    checks["three_words"] += 1
    if lam>1:
        checks["unequal"] += 1

if __name__ == "__main__":
    periods()
    differences()
    arithmetic()
    endpoint()
    for name,n in sorted(checks.items()):
        print(name,n)
    print("all finite identities checked")
