"""Small exact checks for the two signed waiting bounds."""
from fractions import Fraction as F
from itertools import product
from math import log2, prod

def growth():
    ranges = [(F(0), F(1))]
    for _ in range(10):
        ranges = [(a / (1 + a), b / (1 + b)) for a, b in ranges] + [
            (1 / (2 - a), 1 / (2 - b)) for a, b in ranges]
    top = prod((1 + t) * (2 - t) for a, b in ranges
               for t in [min(b, max(a, F(1, 2)))])
    assert len(ranges) == 1024 and top < 2**1171
    assert F(1171, 2048) < F(5718, 10000)
    print("10-bit upper product < 2^1171 verified with integer comparison")
    print("log2(product)/2048 = %.12f" %
          ((log2(top.numerator) - log2(top.denominator)) / 2048))
    lam, a = F(5718, 10000), F(3, 100000)
    for beta in [F(-1, 100000), F(0), F(21402, 100000)]:
        alpha = (max(beta, 0) + a) / (1 - lam)
        assert alpha < F(4999, 10000)
        exponent = ((3 + lam) * alpha / 2 + max(-beta, F(0)) / 2
                    - lam * alpha - a / 2 - (1 + beta) / 2)
        assert exponent == alpha - F(1, 2) + max(-beta, 0)
        assert exponent < -F(1, 10000)
        print("beta %.6f alpha %.9f exponent %.9f"
              % (beta, alpha, exponent))

def changes(seq):
    return sum(x != y for x, y in zip(seq, seq[1:]))

def check_words(h):
    count = 0
    s = 257
    for signs in product((-1, 0, 1), repeat=h):
        suffix = 0
        carry = [0] * (h + 1)
        for i in reversed(range(h)):
            suffix += signs[i] << (h - 1 - i)
            carry[i] = int(suffix < 0)
        if suffix <= 0:
            continue
        count += 1
        bits = [(suffix >> (h - i - 1)) & 1 for i in range(h)]
        assert carry[0] == carry[h] == 0
        assert changes(carry) <= 1 + changes([x for x in signs if x])
        assert all(signs[i] == bits[i] - 2 * carry[i] + carry[i+1]
                   for i in range(h))
        signed = sum(((s + i + 1) * t) << (h-1-i)
                     for i, t in enumerate(signs))
        value = signed + sum(c << (h-1-i) for i, c in enumerate(carry[1:]))
        assert value == sum(((s+i+1) * t) << (h-1-i)
                            for i, t in enumerate(bits))
        W = 0
        for b in range(h+1):
            X = suffix % (1 << b)
            assert ((s+h)*X - W - value) % (1 << b) == 0
            W += b * (((suffix >> b) & 1) << b)
    assert count == (3**h-1)//2
    print("length", h, "positive words", count, "suffixes", count*(h+1))

def check_pairs(limit, height):
    visits = meetings = 0
    def descend(s, x, y, j, last, swaps, changes):
        nonlocal visits, meetings
        if j == height:
            return
        for e in (0, 1):
            visits += 1
            a, u = divmod(2*x+e, s+1)
            b, v = divmod(2*y+e, s+1)
            diff = a-b
            assert u-v == 2*(x-y)-(s+1)*diff
            assert not diff or (x-y)*diff > 0
            jumps = changes + int(last * diff < 0)
            assert jumps <= swaps
            if u == v:
                meetings += 1
            else:
                descend(s+1, u, v, j+1, diff or last,
                        swaps + int((x-y)*(u-v) < 0), jumps)
    for s in range(1, limit+1):
        for x in range(1, s+1):
            for y in range(x):
                descend(s, x, y, 0, 0, 0, 0)
    print("common inputs steps", visits, "meetings", meetings)

if __name__ == "__main__":
    growth()
    check_words(11)
    check_pairs(20, 10)
    print("OK")
