"""Check compressed signed records, the continuous weight cutoff and projections."""
from collections import Counter
from decimal import Decimal, getcontext
from itertools import product
from math import comb
from random import Random


def val(w):
    a = 0
    for b in w:
        a = 2*a + b
    return a


def weight(w):
    return val([(i+1)*b for i, b in enumerate(w)])


def minimal(a):
    ans = []
    while a:
        d = 2-a % 4 if a % 2 else 0
        a = (a-d)//2
        ans.append(d)
    return ans


def check_signed():
    tot = 0
    for k in range(1, 12):
        best = {}
        for w in product((-1, 0, 1), repeat=k):
            x = val(w)
            best[x] = min(best.get(x, k), sum(map(abs, w)))
            tot += 1
        counts = Counter()
        for x, c in best.items():
            rep = minimal(x)
            assert len(rep) <= k+1 and val(rep[::-1]) == x
            assert all(a*b == 0 for a, b in zip(rep, rep[1:]))
            u = sum(map(abs, rep))
            assert u <= c
            counts[u] += 1
        assert all(n <= 2**j * comb(k+2-j, j) for j, n in counts.items())
    print("signed words", tot)


def check_pairs():
    rng = Random(12005)
    total = 0
    for r in range(1, 48):
        for _ in range(100):
            e = [rng.randrange(2) for _ in range(2*r)]
            c = [rng.randrange(2)]
            sig = []
            for x in e:
                choices = [j for j in (0, 1) if abs(x-2*c[-1]+j) <= 1]
                y = rng.choice(choices)
                sig.append(x-2*c[-1]+y)
                c.append(y)
            assert val(sig) == val(e) - (c[0] << (2*r)) + c[-1]
            assert val(sig) == (val(sig[:r]) << r) + val(e[r:]) - (c[r] << r)+c[-1]
            p = val(sig[:r])
            y = (weight(sig[:r]) << r) + r*(val(sig)-(p << r))
            assert abs(weight(sig)-y) <= 2*(1 << r)
            total += 1
    print("projected pairs and centroid errors", total)


def threshold():
    # Compare f(p)+g(p) to 1 by exact integer powers at broad rational cutoffs.
    for a, b, sign in [(8526, 100000, -1), (8527, 100000, 1)]:
        # 2*p + h(p) + (1-p)*h(p/(1-p)) = 2*p - 2*p log p - (1-2p) log(1-2p).
        left = b**b << (2*a)
        right = a**(2*a)*(b-2*a)**(b-2*a) << b
        assert (left > right) == (sign == 1)
    getcontext().prec = 48
    lo, hi = Decimal('0.08526'), Decimal('0.08527')
    for _ in range(122):
        p = (lo+hi)/2
        excess = (2*p-1)*Decimal(2).ln()-2*p*p.ln()-(1-2*p)*(1-2*p).ln()
        if excess > 0:
            hi = p
        else:
            lo = p
    print("numeric root", lo, hi)
    print("exact bracket", "8526/100000", "8527/100000")


if __name__ == "__main__":
    threshold()
    check_signed()
    check_pairs()
