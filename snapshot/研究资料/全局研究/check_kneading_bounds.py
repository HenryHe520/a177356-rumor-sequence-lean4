"""Exact enclosures for the endpoint recurrence, plus small finite word counts."""
from fractions import Fraction as F
from itertools import product

scale = 10**160
lo, hi = scale, 2*scale
while hi-lo > 1:
    mid = (lo+hi)//2
    if mid**5 < 8*scale**5:
        lo = mid
    else:
        hi = mid
assert lo**5 < 8*scale**5 < hi**5
assert lo >= 1515*scale//1000
e = F(1515, 1000)
assert (1-e*(e-1))/e**2+1/(e*e*(e-1)) < F(19, 20)


def orbit(t, m, upper):
    if t is None:
        tl = (2*scale-hi)//2
        th = (2*scale-lo+1)//2
    else:
        assert (scale*t).denominator == 1
        tl = th = int(scale*t)
    u = v = scale*int(upper)
    out = []
    for _ in range(m):
        p = (u*lo)//scale+tl
        q = (v*hi+scale-1)//scale+th
        a, b = (p-int(upper))//scale, (q-int(upper))//scale
        assert 0 <= a == b <= 1
        out.append(a)
        u, v = p-a*scale, q-a*scale
        assert 0 <= u <= v <= scale
    return tuple(out)


def enclosure(bits):
    n = len(bits)
    x = sum(int(b) << (n-i-1) for i, b in enumerate(bits))
    bot, r = divmod(x*10**27, 1 << n)
    top = ((x+1)*10**27) // (1 << n) + 1
    assert top-bot == 1
    return f"[0.{bot:027d}, 0.{top:027d}]"


def counts(a, b):
    words = [()]
    P = [1]
    for j in range(1, len(a)+1):
        num = 1+sum((b[i-1]-a[i-1])*P[j-i] for i in range(1, j+1))
        assert 8**j <= num**5 <= 64**5 * 8**j
        if j <= 21:
            words = [w for c, u in product(range(2), words)
                     if a[:j] <= (w := (c,)+u) <= b[:j]]
            assert len(words) == num
        P.append(num)
    print("words at 21, 112", P[21], P[112])


if __name__ == "__main__":
    for t in [F(1, 20), F(1, 10), F(3, 20), F(1, 5), F(11, 50), None]:
        a, b = orbit(t, 112, False), orbit(t, 112, True)
        opposite = tuple(1-i for i in b)
        if t is None:
            assert opposite == a
        print(t or "centered", enclosure(a), enclosure(opposite))
        counts(a, b)
    b0 = 1 << 20
    assert F(3, 5)*((b0+49)//50)/200-7 > 50
    assert (F(5, 8)**2*2)**50 < F(1, 2)
    assert F((b0-(b0+49)//50-1)*49, b0*50) > F(94, 100)
    assert 30+18 < (1 << 10)//10
