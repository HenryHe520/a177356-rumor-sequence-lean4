"""Compare the consecutive occupied dyadic levels with exact minimum counts."""
from collections import Counter
import numpy as np
from pathlib import Path


def forced(h):
    t = np.arange(1 << h, dtype=np.uint32)
    mask = 1
    weights = []
    for i in range(1, h + 1):
        a = t + i
        k = (1 << i) // (a & -a)
        mask |= k
        weights.append(k)
    first = (~mask) & (mask + 1)
    p = np.log2(first).astype(int) - 1
    return (1 << (np.sum([k < first for k in weights], axis=0) - p)), p


def short_denominators(h, k=6):
    k = min(h, k)
    t = np.arange(1 << h, dtype=np.int64)
    out = np.zeros_like(t)
    for start in range(0, len(t), 1024):
        u = t[start:start+1024]
        c = np.zeros((len(u), 1 << k), dtype=np.int32)
        c[:, 0] = 1
        for i in range(1, h+1):
            a = u + i
            r = np.where(a % (1 << max(0, i-k)) == 0)[0]
            m = a[r] * (1 << k) // (1 << i)
            c[r, :] += c[r[:, None], (np.arange(1 << k) - m[:, None]) & ((1 << k) - 1)]
        assert np.all(c.sum(axis=1) <= (1 << h))
        out[start:start+len(u)] = np.min(np.where(c > 0, c, 1 << h), axis=1)
    return out


def check(h, values):
    mask = (1 << h) - 1
    x = np.arange(1 << h, dtype=np.int64)
    w = sum(j * (x & (1 << j)) for j in range(h))
    exceptions = []
    for t, expected in enumerate(values):
        m = np.bincount(((t + h) * x - w) & mask)
        actual = int(m[m > 0].min())
        assert actual >= expected
        if actual > expected:
            exceptions.append((t, int(expected), actual))
    return exceptions


if __name__ == "__main__":
    sums = {}
    for line in Path("basin_entropy_17.log").read_text().splitlines()[1:]:
        h, avg, _ = line.split()
        # This earlier output rounds a dyadic average to 11 decimal places.
        sums[int(h)] = round(float(avg) * (1 << int(h)))
    print("h forced_sum exact_sum extra max_p sum_using_denominators_at_most_64")
    for h in range(1, 18):
        values, p = forced(h)
        short = short_denominators(h)
        print(h, int(values.sum()), sums[h], sums[h] - int(values.sum()), int(p.max()), short.sum())
        assert short.sum() == sums[h]
        if h <= 13:
            exc = check(h, values)
            assert sum(c - b for _, b, c in exc) == sums[h] - int(values.sum())
            if exc:
                print("strict at (t,forced,actual)", exc)
