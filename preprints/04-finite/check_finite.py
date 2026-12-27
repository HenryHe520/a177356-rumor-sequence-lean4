#!/usr/bin/env python3
"""Read-only checks for the finite-cohort preprint. Python 3.9+, stdlib.

Usage: python check_finite.py PATH
PATH can be the directory containing fold_lift38.log or a snapshot
with exactly one such file. No multi-billion-step loop is executed.
Assertions are required. Nothing is downloaded, created or modified.
"""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import csv
import re

T = 2**38 - 20
N, R = T + 36, T + 82844
M, V1, V2 = 353617531486, 608231808384, 619986226720
S, V, Z = 896633800664, 969355365422, 2071605984630
H, J, K, Q = 8222637803616, 9242825947646, 19150097643616, 19464741184734
D = None


def rows(filename, header=False):
    with (D / filename).open(encoding="ascii", newline="") as fp:
        table = csv.reader(fp, delimiter="\t")
        if header:
            next(table)
        yield from (r for r in table if r)


def ints(filename, header=False):
    for row in rows(filename, header):
        yield tuple(map(int, row))


def step2(x, end):
    return 2 * (2*x % (end-1)) % end


def product():
    # Subset sums, with the two sets generated separately.
    v = u = {0}
    for i in range(20):
        v = v | {(x + (i << i)) % 2**20 for x in v}
    for j in range(16):
        u = u | {x + ((16-j) << j) for x in u}
    assert (len(v), len(u), max(u)) == (78856, 19972, 2**17-18)
    assert all(x % 2 == 0 for x in v | u)
    assert (N+2)//2 == 2*2**36 + 9 and min(v - {0})*2**16 - max(u) >= 18
    size = 2 * len(v) * len(u)
    assert size == 3149824064
    print("Product supports and two-lift cardinality:", size)
    return size


def folding():
    size = product()
    log = (D / "fold_lift38.log").read_text("ascii")
    checkpoints = {N: size}
    m, work = N, 0
    for line in log.splitlines():
        p = line.split()
        if not p or p[0] not in ("packed", "list"):
            continue
        end, count, before = map(int, p[1:4])
        assert m < end and end % 2 == 0 and before == size and 1 <= count <= size
        work += (end - m)//2 * size
        assert work == int(p[5 if p[0] == "packed" else 4])
        size, m = count, end
        checkpoints[m] = size
    expected = {R: 6628923, 311022909472: 18, M: 9, 429207571064: 7,
                577364048638: 4, V1: 4, V2: 4, 758029554638: 2, 951290213722: 1}
    assert all(checkpoints[t] == n for t, n in expected.items())
    assert (m, size, work) == (951290213722, 1, 8083147592071)
    line, = [line for line in log.splitlines() if line.startswith("first common layer")]
    s, d, a, b, p, q = map(int, re.findall(r"\d+", line))
    assert (s, d, a, b) == (S, 154744602258, 204815374884, 92736149801)
    assert (p, q) == tuple(min(4*y, s+1-4*y) for y in (a, b))
    assert p != q and {min(2*y, s+2-2*y) for y in (p, q)} == {d}
    print("Fold log counts, work and last two transitions:", m, work, s, d)


def units_and_orientation():
    direct = {int(n): (int(t), int(x)) for n, t, m, x
              in rows(f"ordinary_extra38_{M}.tsv", True) if n != "-" and int(m) == M}
    signed = [r for r in rows(f"unit38_{M}.tsv", True) if int(r[1]) == 2**33]
    assert len(signed) == 1 and tuple(map(int, signed[0][:4])) == (T, 2**33, M, 2)
    assert direct[T-33] == (2**33, 2)
    units = list(ints("through_V3_38_units.tsv", True))
    assert len(direct) == len(units) == 125
    assert {r[0] for r in units} == set(range(125))
    counts = Counter()
    for j, n, t, x, m, v, death, wait in units:
        y = 1
        for i in range(n+1, T+1):
            y = 2*y % i
        assert n+j == T and y == t and direct[n] == (t, x)
        assert m == V and n + wait == death and n < death <= Z
        assert (x == 0) == (death <= M)
        assert (v == 2) == (death == Z) == (x == 2)
        assert v in (0, 2) and (v == 0) == (death <= V)
        counts[death] += 1
    assert sorted(counts.items()) == [
        (274877906944, 1), (275682647494, 1), (280240980422, 6), (290894474134, 1),
        (301338787672, 7), (321524705024, 8), (345064814766, 4), (M, 25),
        (395822775832, 1), (488142059966, 6), (V, 45), (Z, 20)]
    assert max((r[-1], r[1]) for r in units) == (1796728077829, 274877906801)
    print("Unit records checked:", len(units), "at the upper endpoint:", counts[Z])

    image = defaultdict(set)
    for m, x, *_ in rows("through_V3_38_image.tsv", True):
        image[int(m)].add(int(x))
    assert image[S] == {154744602258, 741889198408}
    assert image[V-2] == {727016524066, 242338841356} and image[V] == {2}
    segments = defaultdict(dict)
    work = 0
    for a, b, x, y, death in ints("verified_signed38.tsv", True):
        assert a < b and x not in segments[a, b] and death == (0 if y else b)
        if a+2 == b:
            assert step2(x, b) == y
        segments[a, b][x] = y
        work += b-a
    assert len(segments) == 11 and sum(map(len, segments.values())) == 49
    assert work == 1160367483036
    t = V1
    for (a, b), mapping in sorted(segments.items()):
        assert a == t and image[a] == set(mapping) and image[b] == set(mapping.values()) - {0}
        t = b
    assert t == V
    print("Late signed spans, branch steps and last directions:", len(segments), work, image[V])


def ledgers():
    absolute = dict(ints("absolute_center37.tsv"))
    by_end, marks = {}, []
    for m, event, x in rows("canonical_after_M.tsv"):
        m, x = int(m), int(x)
        assert m not in by_end and event in ("-", "V", "Z")
        if event != "-":
            assert x == 2
            marks.append((m, event))
        by_end[m] = m if event == "Z" else x
    assert len(by_end) == 804 and marks == [(V1, "V"), (V2, "V"), (V, "V"), (Z, "Z")]
    signed = {}
    for start, stop in ((M, Z), (Z, H), (H, J), (J, Q)):
        t, x = start, 2
        for a, b, local, y in ints(f"replay_signs_{start}_{stop}.tsv"):
            assert a == t < b <= stop and 0 < abs(local) == absolute[b]
            assert 2*y-b-2 == (local if 2*x > a+2 else -local)
            assert 2 <= y <= b and (y == b) == (b in (Z, Q))
            if start == M:
                assert by_end[b] == y
            assert (a, b) not in signed
            signed[a, b] = (x, y)
            t, x = b, y
        assert t == stop and x == (stop if stop in (Z, Q) else 2)
    assert sum(b <= Z for a, b in signed) == 404
    assert [b for (a, b), (_, y) in signed.items() if b > Z and y == 2] == [H, J, K]
    print("Scalar and oriented ledgers coincide at 404 shared cuts.")

    observed, work = {}, 0
    for a, x, b, y, previous in ints("absolute_ordinary_Q37.tsv"):
        assert 0 < previous < b-2 and step2(previous, b) == y
        assert (a, x, b, y) not in observed
        observed[a, x, b, y] = previous
        work += b-a
    assert len(observed) == 8106 and work == 34786270400208
    for (a, b), (x, y) in signed.items():
        if a < Z:
            continue
        p = observed.pop((a, x, b, y % b))
        q = observed.pop((a, a+2-x, b, (b+2-y) % b))
        assert p+q == b
        assert (step2(p, b) == 0) == (b == Q)
        assert (step2(q, b) == 0) == (b in (H, J, K))
    assert not observed
    print("Ordinary segments paired, final two transitions checked:", 8106)
    for n in (Z-1, H-1, J-1, K-1):
        print("a(%s) = %s" % (n, Q-n))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to enable checks.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    args = p.parse_args()
    hits = list(args.root.rglob("fold_lift38.log"))
    if len(hits) != 1:
        p.error("Choose a data directory with exactly one fold_lift38.log")
    D = hits[0].parent
    folding()
    units_and_orientation()
    ledgers()
    print("PASS: table consistency only. Long segment interiors were not replayed.")
