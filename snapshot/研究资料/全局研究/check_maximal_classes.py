"""Compare exact weights, signed switches, and real ordinary backward populations."""
import numpy as np


def weighted(bits, a=0):
    v = 0
    for i, bit in enumerate(bits, a+1):
        v = 2*v + i*bit
    return v


def find_switch(s):
    rng = np.random.default_rng(761+s)
    # Look for an actual common word, then verify it on the scalar recurrence.
    for rep in range(5):
        n = 2048 << rep
        inp = rng.integers(0, 2, size=(150, n), dtype=np.uint8)
        xs = np.full(n, s-1, dtype=np.int64)
        ys = np.zeros(n, dtype=np.int64)
        for i, row in enumerate(inp, s+2):
            xs = (2*xs+row) % i
            ys = (2*ys+row) % i
            matches = np.flatnonzero(xs == ys)
            if not matches.size:
                continue
            x, y = s-1, 0
            diff = [-1, 1]
            for m, e in enumerate(inp[:i-s-1, matches[0]], s+2):
                a, x = divmod(2*x+int(e), m)
                b, y = divmod(2*y+int(e), m)
                diff.append(a-b)
            assert x == y and len(diff) == i-s+1
            left = tuple(int(d == 1) for d in diff)
            right = tuple(int(d == -1) for d in diff)
            assert left != right and weighted(left, s-1) == weighted(right, s-1)
            return left, right
    raise AssertionError(s)


def short_blocks():
    a = b = ()
    s = 16
    jumps = []
    while s <= 3500:
        x, y = find_switch(s)
        a += x
        b += y
        jumps.append(len(x))
        s += len(x)
    assert weighted(a, 15) == weighted(b, 15)
    print('independent blocks', len(jumps), 'end', s-1,
          'short/long', min(jumps), max(jumps),
          'log2 multiplicity at least', len(jumps), flush=True)


def parents(m, group):
    result = set()
    for z in group:
        for b in (0, 1):
            y = z+b*m
            if y % 2 == 0 and 0 < y//2 < m-1:
                r = y//2
                assert 2*r % m == z
                result.add(r)
    return result


def verify(hmax):
    C = [1]
    row = np.zeros(1, dtype=np.int64)
    for h in range(1, hmax+1):
        row = np.concatenate((2*row, 2*row+h))
        counts = np.bincount(row)
        u = counts.argmax().item()
        peak = counts[u].item()
        C.append(peak)
        if h < 3:
            continue
        S = 64 << h
        z = (4 << h) - u
        assert 0 < z < S+h
        g = {z}
        sizes = [1]
        for m in range(S+h, S-3, -1):
            g = parents(m, g)
            sizes.append(len(g))
        sizes.reverse()
        assert sizes[:3] == [0, 2*peak, 2*peak]
        assert peak <= sizes[3] <= 2*peak
        for j in range(h+1):
            assert C[j]*sizes[3+j] <= (j+2)*peak
        if h <= 10:
            targets = [(4 << h)-u]
            for m in range(S+h, S-3, -1):
                allowed = set(targets)
                targets = [r for r in range(1, m-1) if 2*r % m in allowed]
                assert len(targets) == sizes[m-1-(S-3)]
        total = sum(sizes)
        print(h, u, peak, sizes[3], total, round(peak/total, 7),
              'last', *sizes[-min(5, h):], flush=True)
        del counts


if __name__ == '__main__':
    short_blocks()
    verify(23)
