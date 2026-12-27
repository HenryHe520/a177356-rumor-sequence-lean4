"""Integer checks for three samples of the quadratic maximum."""
from random import Random
from fractions import Fraction


def raw_grid(p, numerator):
    # Input y=numerator/2**p. Direct evaluation at every x=a/2**p.
    d = 1 << p
    ans = -1
    for a in range(d + 1):
        z = 2 * (numerator - d) * a
        for k in range(p):
            b = a % (d >> k)
            z += b * ((d >> k) - b)
        ans = max(ans, z)
    return ans


def grid(p, numerator):
    # Horizontal and vertical scales are 2**p and 4**p, respectively.
    base = 0
    r = numerator
    for k in range(1, p + 1):
        d = 1 << (p - k)
        if r >= (k + 1) * d:
            base += d * (2 * r - (k + 2) * d)
            r -= k * d
    return base + max(0, 2 * r - p - 2)


def pos(h, j):
    # (h-1)-st residual when y=j/2**(h-1); v=0 and v=h allowed.
    for k in range(h-1, 0, -1):
        layer = h - k
        tmp = layer << (k - 1)
        if j >= tmp + (1 << (k-1)):
            j -= tmp
    return j


def curvature(h, j):
    q = (h - 1).bit_length() + 3
    lo, mid, hi = [grid(h + q, (2 * j + i) << q) for i in range(3)]
    return Fraction(h * (hi - 2 * mid + lo), 2 * 4**q)


def main():
    rng = Random(1195)
    count = 0
    for p in range(10):
        for x in range((2 << p) + 1):
            assert raw_grid(p, x) == grid(p, x)
            count += 1
    print("independent grid maxima", count)
    total = yes = 0
    for h in [32, 33, 34, 40, 64, 100, 127, 128, 256, 512, 1024]:
        samples = list(range(h + 1))
        samples += [(1 << h) - 1 - j for j in range(h+1)]
        samples += [rng.randrange(1 << h) for _ in range(500)]
        hit, miss = set(), set()
        for j in samples:
            v = pos(h, j)
            d = curvature(h, j)
            assert (4 * d > 9) == (2 * v == h)
            # The rightmost interval is the reflection of the leftmost.
            # With v=h the parameter v/2**(h-1) itself takes the upper branch.
            assert d == curvature(h, v if v < h else 0)
            if 2 * v == h:
                yes += 1
                hit.add(d)
            else:
                miss.add(d)
            total += 1
        assert len(hit) == 1 - h % 2
        print("h", h, "max miss", float(max(miss)),
              "hit", float(next(iter(hit))) if hit else "-")
    print("tested", total, "hits", yes)


if __name__ == "__main__":
    main()
