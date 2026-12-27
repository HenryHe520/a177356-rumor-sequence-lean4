"""Exact checks for unsigned folded centres, masks and legal signed loops."""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from math import comb

HERE = Path(__file__).resolve().parent


def centers():
    parts = (HERE / "verify_route.log").read_text(encoding="utf-8-sig").splitlines()
    assert parts[-1] == "OK"
    rows = [line.split() for line in parts if line and line[0].isdigit()]
    assert int(rows[-1][0]) == 353617531486
    assert all((prev == "1") == (kind == "U") for m, kind, prev, v, c in rows)
    returns = [2] + [int(m) - 2 for m, kind, prev, v, c in rows if kind == "U"]
    assert len(returns) == 16
    print("Centre returns and number of words from the recorded events")
    for j, m in enumerate(returns):
        print(m, 2 << j)
    y = 0
    actual = []
    for i in range(1, 1_000_001):
        y = abs(2 * y - i)
        if not y:
            actual.append(i)
    assert actual == [s for s in returns if s <= 1_000_000]
    first = next(m for m in returns if m > 13335100096)
    assert first == 129465909326
    replay = (HERE / "verify_sharp_32.log").read_text(encoding="utf-8-sig").splitlines()
    events = [a for line in replay if (a := line.split())[0] == "layer"
              and (1 << 32) < int(a[1]) <= first + 2 and int(a[-1]) <= 2]
    assert [int(e[1]) for e in events] == [5112219366, 6984416710, 39554086678, first + 2]
    assert all(int(e[3]) > 1 and e[-1] == "2" for e in events[:-1])
    assert events[-1][3] == "1" and events[-1][-1] == "2"
    print("Independent first million, witness contacts and recorded centre", first)


def compare_fold():
    tested = 0
    for t in range(0, 601):
        for y0 in range(t + 2):
            y = abs(2 * y0 - (t + 1))
            f = (t + 3 - y) // 2
            assert 2 * f + y == t + 3 and 1 <= f <= (t + 3) // 2
            if t % 2 == 0:
                p = (t + 3 - f) // 2 if f & 1 else f // 2
                assert 1 <= p <= (t + 2) // 2 and min(2 * p, t + 3 - 2 * p) == f
            g = min(2 * f, t + 4 - 2 * f)
            assert (g == 1) == (y == 0)
            assert 2 * g + abs(2 * y - (t + 2)) == t + 4
            tested += 1
    print("Folded transitions, including wrong parity", tested)


def direct():
    pairs = 0
    for m in range(1, 13):
        result = Counter()
        for sigma in product((1, -1, 0), repeat=m):
            if sum(i * x << (m - i) for i, x in enumerate(sigma, 1)):
                continue
            mask = 0
            d = 0
            last = j = k = possible = 0
            for i, x in enumerate(sigma, 1):
                possible += (2 * abs(d) <= i + 1)
                if x:
                    j += (last == -x)
                    last = x
                else:
                    k += 1
                    mask |= 1 << (i - 1)
                d = 2 * d - i * x
                assert abs(d) <= i + 1
            assert j + k <= possible
            result[mask] += 1
            pairs += 1
        counted = Counter()
        for mask in range(1 << m):
            y = 0
            r = 0
            for i in range(1, m + 1):
                if mask >> (i - 1) & 1:
                    y *= 2
                else:
                    r += (y == 0)
                    y = abs(2 * y - i)
                if y > i + 1:
                    break
            else:
                if y == 0:
                    counted[mask] = 1 << r
        assert result == counted
    print("Complete enumeration of signs vs. masks through 12", pairs, "loops")


def tables():
    counts = {(0, 0): (1, 1)}
    for i in range(1, 161):
        nxt = {}
        for (y, k), (masks, signs) in counts.items():
            for z, l, times in [(2 * y, k + 1, 1), (abs(2 * y - i), k, 2 if not y else 1)]:
                if z <= i + 1:
                    p, b = nxt.get((z, l), (0, 0))
                    nxt[z, l] = p + masks, b + signs * times
        counts = nxt
        if i in (78, 96, 160):
            values = [counts.get((0, k), (0, 0)) for k in range(i + 1)]
            assert all(p <= min(b, comb(i, k)) for k, (p, b) in enumerate(values))
            print("M", i, "k=0..6 (masks, words)", values[:7])
            if i == 96:
                assert sum(b for p, b in values) == 125268769620790399
            if i == 78:
                assert values[0] == (1, 4)


def adaptive():
    for t, u in [(100, 205), (700, 925), (512, 850)]:
        # Worst case number of available blank positions independent of choices
        cost = [0] * (u + 2)
        for i in range(u, t, -1):
            old = cost
            cost = []
            for y in range(i + 1):
                c = old[abs(2 * y - i)]
                if 2 * y <= i + 1:
                    c = 1 + min(c, old[2 * y])
                cost.append(c)
        q = min(min(cost), 31)
        masks = set()
        r = 3
        for ranks in combinations(range(1, q + 1), r):
            y = cost.index(min(cost))
            mask = 0
            j = 0
            for i in range(t + 1, u + 1):
                if 2 * y <= i + 1:
                    j += 1
                    if j in ranks:
                        mask |= 1 << (i - t - 1)
                        y *= 2
                        continue
                y = abs(2 * y - i)
            assert j >= q and mask.bit_count() == r
            masks.add(mask)
        assert len(masks) == comb(q, r)
        print("Interval", t, u, "minimum available steps", min(cost),
              "distinct adaptive choices", len(masks))


if __name__ == "__main__":
    centers()
    compare_fold()
    direct()
    tables()
    adaptive()
    print("OK")
