"""Signed first meetings. Use python -B check_meeting_layers.py [depth]."""
from fractions import Fraction
import sys


def digits(n):
    return (0, n, -n, 2*n-1, 1-2*n, 3*n-1, 1-3*n, n-1, 1-n)


def fresh(j, new):
    """Recover the forced first digit from the other j+1 base-four digits."""
    m = 4**(j+1)
    out = []
    for K0, holes in new.items():
        for K in range(K0, 4*m, m):
            n = K+j+1
            for t in (-1, 0, 1):
                w = n + (2*n-1)*t
                if w % 4 == 0 and (-w//4) % m in holes:
                    out.append(2*n % (8*m))
    return sorted(out)


def next_holes(j, tables):
    """j+1 base-four digits, all low projections previously computed."""
    m = 4**j
    new = {}
    for k, prev in tables[-1].items():
        for K in range(k, 4*m, m):
            n = K+j
            tests = []
            for i, tab in enumerate(tables):
                mask = 4**(i+1)-1
                key = (n-1-i) & mask
                if key in tab:
                    tests.append((mask, tab[key]))
            choices = [tuple(d for d in digits(n) if d % 4 == a) for a in range(4)]
            candidates = {(4*x+d) % (4*m) for x in prev for d in digits(n)}
            holes = {a for a in candidates
                     if all(any((((a-d)//4) & mask) in old for mask, old in tests)
                            for d in choices[a % 4])}
            if holes:
                new[K] = holes
    return new


def excluded(n, h):
    return bool(n % 2) or any((n-d) % (1 << (d+3)) == (1 << (d+2))
                              for d in range(0, h-2, 2))


def exact_word_check(h):
    """Forward over signed words, retain possible n = W(x)/x, x odd."""
    m = 1 << h
    found = set()
    def visit(i, x, w):
        if i == h:
            found.add((w*pow(x, -1, m)) % m)
            return
        for t in (-1, 0, 1):
            visit(i+1, x+(t << i), w+i*(t << i))
    visit(1, 1, 0)
    assert found == {n for n in range(m) if not excluded(n, h)}
    return len(found)


def orbit_check(h):
    """Independent positive ordinary and folded first meetings in one period."""
    m = 1 << h
    for n in range(8*m, 9*m):
        s = n-h
        states = list(range(1, s))
        for i in range(s+1, n):
            states = [2*x % i for x in states if 2*x % i > 0]
        seen, folded = {}, {}
        have = together = False
        for x in states:
            r = 2*x % n
            if not r:
                continue
            a, b = min(x, n+1-x), min(r, n+2-r)
            have |= seen.setdefault(r, x) != x
            together |= folded.setdefault(b, a) != a
        assert have == together == (not excluded(n, h)), (h, n)
    return m


def main(depth):
    print("brute signed periods", [exact_word_check(h) for h in range(1, 14)])
    print("positive orbit periods", [orbit_check(h) for h in range(1, 10)])
    tables = []
    density = Fraction(3, 8)
    print("j h phases holes max_den new_first_meeting_obstructions")
    for j in range(depth+1):
        new = next_holes(j, tables) if j else {0: {2}}
        tables.append(new)
        h = 2*j+5
        missing = fresh(j, new)
        d = h-3
        expected = [] if excluded(d, h-2) else [d+(1 << (d+2))]
        max_den = max((4**(j+1)//(K & -K) if K else 1) for K in new)
        print(j, h, len(new), sum(map(len, new.values())), max_den, missing, flush=True)
        assert missing == expected, (j, expected)
        density -= Fraction(len(missing), 1 << h)
    print("verified through h =", h+1, "candidate density", density, float(density))
    print("No inference for untested depths.")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 28)
