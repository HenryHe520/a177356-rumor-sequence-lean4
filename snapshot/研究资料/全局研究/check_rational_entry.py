"""Exact entry, rational orbit and extremum prefix checks; descriptive frequencies."""
from fractions import Fraction as F
from functools import cache
from collections import Counter
from random import Random

def shift(x):
    return 2*x - int(x >= F(1,2))

@cache
def weights(x):
    if x in [0,1]:
        return 2*x,2*x
    y = x
    rho = total = F(0)
    d = 1
    while True:
        rho += y / d
        total += y * (1-y) / (d*d)
        y = shift(y)
        d *= 2
        if y == x:
            return rho * d / (d-1),2*x-total*d*d/(d*d-1)

def entries():
    lines = sorted({F(p,q) for q in range(1,16,2) for p in range(q+1)})
    checks = continuations = starts = 0
    for a in lines:
        rho,C = weights(a)
        p,q = a.as_integer_ratio()
        y = shift(a)
        eta,K = weights(y)
        assert eta == 2*rho-2*a
        assert K == 4*C-4*a*a-2*(2*a-y)
        if q > 1:
            assert (rho*q).denominator > 1
            assert (rho*q).denominator <= 2**q-1
        for m in range(2**16,2**16+96):
            u0 = a*m+rho
            for r in range(int(u0)-3,int(u0)+4):
                if not 1 <= r <= m+1 or abs(r-u0) > 3:
                    continue
                U = r-u0
                assert abs(U) >= F(1,q*(2**q-1))
                step = int(2*r>m+2)
                r1 = 2*r - (m+1)*step
                assert r1 - (m+1)*y-eta == 2*U
                for b in [0,1]:
                    if (r+m*b)%2:
                        continue
                    prev = (r+m*b)//2
                    if not 1 <= prev <= m:
                        continue
                    target = (a+b)/2
                    same = target in lines and abs(prev-(m-1)*target-weights(target)[0]) <= 3
                    assert same == ((p+b)%2 == 0)
                    if same:
                        assert 2*(prev-(m-1)*target-weights(target)[0]) == U
                        continuations += 1
                    else:
                        starts += 1
                        # Extend backwards in the congruence, not necessarily inside the physical strip.
                        X = b
                        W = 0
                        j = 1
                        Jq = q*r - m*p
                        v = prev
                        while j < 12:
                            assert m*(q*X+p) % (1<<j) == (q*W-Jq) % (1<<j)
                            assert (q*X+p)%2
                            checks += 1
                            bb = v & 1
                            if bb and (m-j)%2 == 0:
                                break
                            v = (v+(m-j)*bb)//2
                            X += bb << j
                            W += (j*bb) << j
                            j += 1
    print("directions",len(lines),"entries",starts,"continued",continuations,"congruences",checks)

def digits(T,r,h):
    # 4^j S_T = S_(T+j) + s with 0 <= S_(T+j) <= 2*(T+j+1).
    s = x = 0
    w = r
    j = 0
    while j < h+96:
        j += 1
        b = int(2*w > T+j+1)
        s = 4*s + b*(4*w-T-j-2)
        x = 2*x+b
        w = 2*w-(T+j)*b
        assert 1 <= w <= T+j+1
        if j >= h+48:
            k = 2*(j-h)
            if s >> k == (s+2*(T+j+1)) >> k:
                return x >> (j-h),s >> k
    raise ArithmeticError("inconclusive interval")

def sample(n,count):
    N = 1 << n
    rng = Random(177356+n)
    for a, J in [(F(0),1),(F(1),0),(F(1,3),3),(F(3,7),-1)]:
        p,q = a.as_integer_ratio()
        rho,C = weights(a)
        U = J-rho
        # The intercept is integral, so sampling T multiples of q suffices.
        b0,b1,b2 = n//2-7,3*n//4,3*n//2
        h = b2+2
        hist,mid = Counter(),Counter()
        for _ in range(count):
            T = q * rng.randrange((N+q-1)//q,(2*N+q-1)//q)
            r = p*T//q + J
            x,s = digits(T,r,h)
            beta = a*a*T+2*a*J-C
            assert s >> (2*(h-b0)) == int(beta*4**b0)
            assert x >> (h-(n-7)) == min(int(a*2**(n-7)),2**(n-7)-1)
            assert F(s+1,4**h) > beta
            assert abs(F(s,4**h)-beta-U*U/T) <= F(10000*n,N*N)
            hist[((x >> (h-b2)) & 1)*4 + ((s >> (2*(h-b2))) & 3)] += 1
            mid[(s >> (2*(h-b1))) & 3] += 1
        print("n",n,"slope",a,"J",J,"mid",[mid[i] for i in range(4)],
              "joint",[hist[i] for i in range(8)])

if __name__ == "__main__":
    entries()
    sample(40,2048)
    print("OK")
