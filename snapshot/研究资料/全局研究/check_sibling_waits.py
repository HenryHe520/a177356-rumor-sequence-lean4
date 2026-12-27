"""Finite checks of the two child identities and the cutoff weights."""
from fractions import Fraction
from collections import Counter
from itertools import product


def check_bounds():
    unit = 10**7
    # Certify strict upper bounds on X = 2^(-149/250) and each rational power.
    x = int(2**(-149/250) * unit) + 1
    assert (x**250 << 149) > unit**250

    def upper(p):
        num, den = Fraction(p, 1000).as_integer_ratio()
        u = int((x / unit)**(num/den)*unit) + 1
        assert u**den * unit**num > x**num * unit**den
        return u
    for exps in [[1310, 2124], [1000, 2628], [2000, 3000, 3150],
                 [2124, 2628, 3437]]:
        total = sum(map(upper, exps))
        assert total < unit
        print("weights (thousandths)", exps, "upper", total, "/", unit)


def check_carry_counts():
    a = {(0, 0, 0)}
    for k in range(1, 13):
        a = {(2*v+d, 2*w+c, t)
             for v, w, c in a for d, t in product(range(2), repeat=2)
             if 0 <= d+2*c-t <= 2}
        assert len(a) == 3**k
    print("top carry records at length 12, including next carry", len(a))


def first(s, den, value, cutoff, start=0, word=0):
    for j in range(start+1, cutoff+1):
        step = (s+j)*den
        b = int(2*value >= step)
        value = 2*value-step*b
        word = 2*word+b
        if b and value <= 2*den:
            return j, value, word
    return None


def weight(k, x):
    return sum(i << (k-i) for i in range(1, k+1) if (x >> (k-i)) & 1)


def check_pair(n, s, den, p1, p2, counts, mid=0, side=0):
    if not p1 or not p2:
        return
    N, L = 1 << n, n-1
    a, b = p1[0], p2[0]
    v = max(a, b)
    k = v-L
    Q = 1 << k
    x, y = p1[2] << (v-a), p2[2] << (v-b)
    z = x+y
    assert 0 < z < Q
    tail = (p1[1] << (v-a)) + (p2[1] << (v-b))
    assert tail <= 4 * den * (1 << abs(a-b))
    assert (N*Q-(s+L)*z-weight(k, x)-weight(k, y))*den == tail
    assert 0 <= N*Q-(s+L)*z <= 8*Q
    carry = [0]*(k+2)
    for i in range(k, 0, -1):
        sm = ((x >> (k-i)) & 1) + ((y >> (k-i)) & 1) + carry[i+1]
        carry[i], bit = divmod(sm, 2)
        assert bit == (z >> (k-i)) & 1
    assert carry[1] == 0
    assert sum(carry[i] << (k+1-i) for i in range(1, k+1)) == (
        weight(k, x)+weight(k, y)-weight(k, z))
    if not mid:
        counts["pair"] += 1
        return
    m = mid-L
    assert k >= m+L+1
    for i in range(m+1, m+L+1):
        assert (x >> (k-i)) & 1 == side
        if ((z >> (k-i)) & 1) != side:
            assert all(c == side for c in carry[m+1:i+1])
            counts["forced"] += 1
    counts["triple_"+str(side)] += 1


def check_trees():
    counts = Counter()
    for n in range(3, 8):
        N = 1 << n
        den = N
        cutoff = 4*n+3
        for s in range(N, 2*N):
            for r in range(2*den+1):
                a, b = sorted((first(s, den, r, cutoff), first(s, den, 2*den-r, cutoff)),
                              key=lambda t: t[0] if t else cutoff+1)
                if b is None:
                    continue
                assert a[0] >= n
                check_pair(n, s, den, a, b, counts)
                for side in [0, 1]:
                    c = first(s, den, a[1]+side*(s+a[0])*den, cutoff, a[0], a[2]-side)
                    check_pair(n, s, den, c, b, counts, a[0], side)
    print(sorted(counts.items()))
    assert all(counts[k] for k in ("pair", "triple_0", "triple_1", "forced"))


if __name__ == "__main__":
    check_bounds()
    check_carry_counts()
    check_trees()
