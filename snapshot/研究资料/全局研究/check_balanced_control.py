"""Exact checks of balanced common controls. No hypothesis about infinite paths."""
from itertools import product
from collections import Counter

A = (-1, 2)
D = (-1, 0, 4)
J = (-1, 0, 3, 2)


def B(h):
    return (-1, 0, 1) + (3,) * h + (4, 4)


def stepword(t, xs, word, bound):
    c, val = 0, 0
    ys = list(xs)
    for m, a in enumerate(word, t + 1):
        val = 2 * val + a
        c = 2 * c - a
        assert 0 <= c <= bound and c == -val
        xs = [(2 * x + a) % m for x in xs]
        ys = [c + (2 * y - c) % m for y in ys]
        assert all(x + c == y for x, y in zip(xs, ys))
    assert val == 0 and xs == ys
    return xs


def alphabet():
    counts = {}
    for r in range(1, 5):
        found = 0
        for length in range(1, 9):
            # Use the identity for the final digit, no assumption on earlier carries.
            for prefix in product(range(-1, r + 1), repeat=length-1):
                carry = 0
                for e in prefix:
                    carry = 2 * carry - e
                last = 2 * carry
                if not -1 <= last <= r:
                    continue
                w = prefix + (last,)
                xs = list(range(9))
                out = stepword(9, xs, w, r-1)
                for x, y in zip(xs, out):
                    raw, hit = x, False
                    for i in range(10, 10 + length):
                        raw = 2 * raw % i
                        hit |= raw < r - 1
                    assert hit or raw == y
                found += 1
        counts[r] = found
    print("balanced words, lengths 1..8, upper digit -> count:", counts)


def event(s, cap):
    x = 2
    for i in range(s+1, cap + 1):
        x = 2 * x % i
        if x <= 2:
            return ("ZUV"[x], i + (x == 1))


def short():
    hist = Counter()
    for s in range(32, 6101, 2):
        evt = event(s, s + 4000)
        if evt is None or evt[0] != 'U':
            continue
        n = evt[1]
        for pulse in (A, D):
            w = pulse + (0,) * (n-s+1-len(pulse)-len(D)) + D
            assert len(w) == n-s+1
            assert stepword(s-1, [0, 1], w, 2) == [0, 0]
            hist[str(pulse)+" plus D"] += 1
        w = (-1,) + (1,)*(n-s-2) + (0,4)
        assert stepword(s-1, [0,1], w, 2) == [0,0]
        hist['one negative ending in 4'] += 1
        v = event(n, n+8000)
        if v and v[0] == 'V':
            j = v[1]
            w = A + (0,) * (n-s-4) + J + (0,) * (j-n-1)
            assert len(w) == j-s+1
            assert stepword(s-1, [0, 1], w, 2) == [0, 0]
            hist['A plus J then V'] += 1
            w = (-1,) + (1,)*(n-s-2) + (0,3,2) + (0,)*(j-n-1)
            assert stepword(s-1, [0,1], w, 2) == [0,0]
            hist['one negative ending in 32 then V'] += 1
    print("U pairs from 2, at most 4000 steps:", dict(hist))


def long():
    # Include every y from [0,p-1) with raw values >=2 at p,p+1 and a V next,
    # together with the initially absorbed point 0.
    hist = Counter()
    for k in range(5, 13):
        m = 2**k
        p = m-k+1
        # Follow one image for each starting integer. A raw 2 at p from 1
        # is also admissible.  It needs a direct contact after p+1.
        group = [0]
        times = set()
        last = m
        for y in range(1, p-1):
            x = 2*y % p
            if x < 2:
                continue
            x = 2*x % (p+1)
            if x < 2:
                continue
            for i in range(p+2, m+301):
                x = 2*x % i
                if x <= 2:
                    if x == 2:
                        group.append(y)
                        times.add(i)
                        last = max(last, i)
                    break
        q = 1 << (last.bit_length()+1)
        q = q - (q.bit_length()-1) + 1
        h = q-p-3
        w = B(h) + (0,)*(q.bit_length()-1-1)
        assert p-1 + len(w) == (1 << (last.bit_length()+1))
        assert not any(stepword(p-1, group, w, 3))
        hist['groups'] += 1
        hist['paths'] += len(group)
        hist['distinct V times across tests'] += len(times)
        hist['max group'] = max(hist['max group'], len(group))
        print("power", m, "release", p, "size", len(group),
              "V times", len(times), "last contact or power", last,
              "finish", p-1+len(w))
    print("long pulses:", dict(hist))


if __name__ == '__main__':
    alphabet()
    short()
    long()
