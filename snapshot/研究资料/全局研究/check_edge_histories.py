"""Compare all overlapping endpoint histories with direct ordinary reduction."""
from collections import defaultdict
from functools import lru_cache


def follow(t, z, u):
    for m in range(t + 1, u + 1):
        z = (2 * z) % m
    return z


@lru_cache(None)
def mult(s, depth):
    r = [0]
    for i in range(depth):
        r += [v + ((s - i) << i) for v in r]
    mask = (1 << depth) - 1
    return sum((v & mask) == 0 for v in r)


def check(h, variable):
    n = 4 * 7 * 4**h
    stop = n + 19 + h + 4
    bad = [set() for _ in range(stop - n + 1)]
    bad[-1].update(r for r in range(1, stop) if r % 7 in (1, 3, 4, 6))
    for t in range(stop - 1, n - 1, -1):
        bad[t - n].update(z for z in range(1, t)
                          if (2 * z) % (t + 1) in bad[t + 1 - n])
    rows = defaultdict(list)
    for t in range(n, n + 19):
        for side, ds in enumerate(((1, 3, 5, 7), (3, 4, 5, 7))):
            for b in ds:
                depth = 1 + (t + b + 2 * side) % h if variable else h
                y = t + 2 - b if side else b
                s = t + depth
                terminal = follow(t, y, s)
                assert terminal == (s + 2 - (b << depth) if side else b << depth)
                for u in range(t, s):
                    rows[u].append((s, terminal, y in bad[t - n]))
    all_links = used = 0
    for u, requests in sorted(rows.items()):
        destinations = defaultdict(set)
        for s, terminal, _ in requests:
            destinations[s].add(terminal)
        groups = defaultdict(list)
        for r in range(1, u):
            y = r
            for s in range(u + 1, max(destinations) + 1):
                y = (2 * y) % s
                if y in destinations.get(s, ()):
                    groups[s, y].append(r)
        seen = set()
        for s, terminal, selected in requests:
            group = groups[s, terminal]
            assert len(group) == mult(s, s - u)
            assert all((r in bad[u - n]) == selected for r in group)
            assert seen.isdisjoint(group)
            seen.update(group)
            all_links += len(group)
            used += len(group) * selected
    mass = sum(map(len, bad))
    assert used <= mass
    return len(rows), all_links, used, mass


if __name__ == '__main__':
    for h in range(1, 7):
        for variable in (False, True):
            print(h, 'mixed' if variable else 'fixed', *check(h, variable))
