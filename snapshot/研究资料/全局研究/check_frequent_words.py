"""Integer checks of the short-period alternative and frequent-word argument."""
from collections import Counter
from math import gcd, factorial, prod
from random import Random
from check_rational_runs import primes, valuation, step_bound

rng = Random(251225)
cnt = Counter()


def check_degree():
    for _ in range(3000):
        # Arrange b | (2^R-1)^(d+1), including genuinely higher degrees.
        R = rng.randrange(2, 21)
        V = (1 << R) - 1
        d = rng.randrange(1, 8)
        b = prod(s ** rng.randint(1, (d+1)*valuation(V, s)) for s in primes(V))
        a = rng.randrange(1, b)
        while gcd(a, b) != 1:
            a = rng.randrange(1, b)
        for l in range(d, 0, -1):
            V = (pow(2, R, b)-1) % b
            assert pow(V, l+1, b) == 0
            # (l-1) differences and one unit difference give the slope.
            j = rng.randrange(15)
            h = [rng.randrange(1, 7) for _ in range(l-1)]
            shifts = h + [1]
            v = [a*pow(2, j+n*R, b) % b for n in range(sum(shifts)+2)]
            for t in shifts:
                v = [(y-x) % b for x, y in zip(v, v[t:])]
            slope = (a*(1 << j)*prod(h)*pow(V, l, b)) % b
            assert v == [slope, slope]
            u = b//gcd(pow(V, l, b), b)
            R *= u
            assert pow(pow(2, R, b)-1, l, b) == 0
            cnt["degree drops"] += 1
            cnt["strict step increases"] += int(u > 1)
        assert pow(2, R, b) == 1


def check_small_prime_bound():
    for m in range(1, 7):
        B = 1 << (m+4)
        v = factorial(B)
        for r in range(3, B+1, 2):
            if primes(r) != [r]:
                continue
            e = valuation((1 << (r-1))-1, r) + valuation(v, r)
            assert e+(B.bit_length()-1) <= 3*B
            assert pow(2, v, r**e) == 1 and pow(2, v, r**(e+1)) != 1
            cnt["factorial valuation checks"] += 1


def check_windows():
    # Cyclic entropy argument parameters for non-power-of-two h.
    # Check all starts, including those past the wrap, when conditioning on J.
    for h in [5, 6, 7, 9, 10, 11, 13]:
        for ell in range(1, h.bit_length()):
            if ell*2 > h:
                continue
            Q = 1 << ell
            for _ in range(30):
                P = rng.randrange(2, h//ell+1)
                positions = {}
                for j in range(h):
                    u = tuple(j+i*ell for i in range(P))
                    wrap = sum(x < h for x in u)
                    key = (-j % Q, wrap)
                    params = tuple(-(x % h) % Q for x in u)
                    assert positions.setdefault(key, params) == params
                    cnt["wrapped parameter checks"] += 1
                A, E, p = rng.randrange(-100,101), rng.randrange(-100,101), rng.randrange(1,32,2)
                inv = pow(p,-1,1 << h)
                buckets = {}
                for x in rng.sample(range(1 << h),min(100,1 << h)):
                    W = sum(i << i for i in range(h) if x >> i & 1)
                    y = ((W-A*x-E)*inv) % (1 << h)
                    j = rng.randrange(h-ell+1)
                    u, v = (x >> j) % Q, (y >> j) % Q
                    Wu = sum(i << i for i in range(ell) if u >> i & 1)
                    g = (Wu-(A-j)*u-p*v) % Q
                    key = (j,x % (1 << j), y % (1 << j))
                    assert buckets.setdefault(key,g) == g
                    cnt["window congruences"] += 1

def check_boundaries():
    for k in [96,128,160,256,512,1024]:
        for p in [1,3,5,7,9]:
            for i in [1,2,11,17]:
                for high in [False,True]:
                    M = p << k
                    r = p*rng.randrange(1, (1 << (k//4)))
                    t = M+k+i
                    z = t+2-r if high else r
                    for j in range(1,30):
                        if r % p or r.bit_length()+k.bit_length()+12 > k:
                            break
                        D = r//p
                        w = 0
                        for _ in range(k):
                            t += 1
                            z *= 2
                            bit = int(z>t)
                            z -= t*bit
                            w = w*2+bit
                            assert 0 < z < t+2
                        if high:
                            w ^= (1 << k)-1
                        assert w == D-1
                        high = not high
                        r = t+2-z if high else z
                        assert r == step_bound(D,j,k)+i*D
                        cnt["shifted exact k-bit runs"] += 1
                        cnt["non-unit p runs"] += int(p > 1)


def leading():
    # Only for p=1. Exactly compute the first bits of the large integer,
    # keeping the D-1 correction, without forming a k^2 bit sequence.
    k, i, r, J = 32768, 101, 57, 1152
    counts = [Counter() for _ in range(2)]
    for j in range(1,J+1):
        assert r.bit_length() <= k-100
        w = r-1
        if j > J//10:
            v = w >> (w.bit_length()-5)
            assert 16 <= v < 32
            counts[j % 2][v-16] += 1
        # W by the identity that sums truncations to higher bits.
        # Use bit planes of the index to avoid O(number of ones) big integers.
        W, t = 0, 1
        while t < r.bit_length():
            mask = ((1 << (((r.bit_length()+2*t-1)//(2*t))*(2*t))) - 1)//((1 << t)+1) << t
            W += t*(mask & r)
            t *= 2
        if j < 50:
            assert ((j+1)*k+i)*r-W+2*(r&-r) == step_bound(r,j,k)+i*r
        r = ((j+1)*k+i)*r-W+2*(r&-r)
    print("k, shift, D1, J =", k, i, 57, J)
    print("leading four bits after 1, even and odd j (small-side words)")
    for row in counts:
        print([row[b] for b in range(16)])
        assert len(row)==16


if __name__ == "__main__":
    check_degree()
    check_small_prime_bound()
    check_windows()
    check_boundaries()
    for key, val in sorted(cnt.items()):
        print(key, val)
    leading()
    print("all integer checks passed")
