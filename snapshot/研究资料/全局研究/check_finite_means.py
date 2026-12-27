"""Compare odd subset sums, prefix counting and the ordinary positive orbit."""
from collections import Counter, defaultdict


def add(tab, z, c, total, lo, hi):
    if z in tab:
        a, b, l, h = tab[z]
        tab[z] = a+c, b+total, min(l, lo), max(h, hi)
    else:
        tab[z] = c, total, lo, hi


def sums(t, H):
    """All odd words of each length, no partial residual checks."""
    out = defaultdict(dict)
    W = [0] * (1 << H)
    for i in range(H):
        shift = 1 << i
        for a in range(shift):
            W[a + shift] = W[a] + i*shift
    for h in range(1, H+1):
        for x in range(1, 1 << h, 2):
            v, u = divmod((t+h)*x-W[x], 1 << h)
            if not u:
                assert h % 2 == 0 and 1 <= v <= t+1
                r = min(v, t+2-v)
                k = 1 + (2*r == t+2)
                add(out[r], t+h, k, k*x, x, x)
    return out


def moments(t, r, H):
    tab = {}
    add(tab, r, 1, 0, 0, 0)
    add(tab, t+2-r, 1, 0, 0, 0)
    for m in range(t+1, t+H+1):
        new = {}
        for z, (c, s, l, u) in tab.items():
            for b in range(2):
                y = 2*z - m*b
                if 0 <= y <= m+1:
                    add(new, y, c, 2*s+c*b, 2*l+b, 2*u+b)
        tab = new
        yield m, tab.pop(0, None)


def verify(t, r, H, counts, brute=None):
    z, u, c0, previous = r, 0, None, None
    trace = []
    for m, hit in moments(t, r, H):
        if brute is not None:
            assert brute.get(m) == hit
            counts["brute_layers"] += 1
        counts["layers"] += 1
        y = (2*z) % m
        if y == 1:
            u += 1
            counts["U"] += 1
        event = y == 0 or (y == 2 and z != 1)
        z = y or 2
        assert bool(hit) == event
        if not hit:
            continue
        c, s, low, high = hit
        Q = 1 << (m-t)
        assert c == 1 << u and 2*s == (low+high)*c
        diff = 2*s - Q*c
        assert diff
        sign = diff > 0
        assert (abs(diff)*(t+1) < Q*c) == (u > 0)
        assert (diff*(t+1) < Q*c) == (u > 0 or not sign)
        if c0 is None:
            predicted = sign if u else not sign
            kind = "first_U" if u else "first_plain"
        elif c > c0:
            predicted = sign
            kind = "increase"
        else:
            predicted = sign != previous
            kind = "equal"
        assert predicted == (y == 0)
        counts[kind + ("_Z" if predicted else "_V")] += 1
        c0, previous = c, sign
        trace.append((m, c, "+" if sign else "-", "Z" if predicted else "V"))
    return trace


if __name__ == "__main__":
    c = Counter()
    for t in range(4, 66, 2):
        data = sums(t, 16)
        for r in range(1, t//2+2):
            verify(t, r, 16, c, data.get(r, {}))
    for t in range(4, 130, 2):
        for r in range(1, t//2+2):
            verify(t, r, 1300, c)
    for t, r, h in [(4, 3, 2500), (40, 2, 3000), (131180, 2, 682)]:
        print((t, r), verify(t, r, h, c))
    print(sorted(c.items()))
    assert all(c[f"{k}_{d}"] for k in ("equal", "increase", "first_U", "first_plain")
               for d in ("Z", "V"))
