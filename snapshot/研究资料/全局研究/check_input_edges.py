"""Exact comparisons of edited and unedited trajectories and of the edge sets."""
from collections import Counter, defaultdict
from random import Random


def image_table(s, m):
    out = list(range(m))
    for j in range(m, s, -1):
        out = [out[(2*x) % j] for x in range(j-1)]
    return out


def check_input_graph():
    for m in (4096, 8192, 16384, 32768):
        s = m - 19
        a = image_table(s, m)
        vertices = set(a)
        # Use only inputs that lead to the all-zero quotient word
        for b, q, R in [(1, 1, 2), (1, 2, 1), (2, 1, 1)]:
            t = s - b
            runs = 0
            for r in range(q):
                ys = range(1 + (r - 1) % q, t // (1 << b), q)
                images = []
                for e in range(1 << b):
                    row = []
                    for x in ys:
                        z = x
                        for i in range(b):
                            z = 2*z + ((e >> (b - 1 - i)) & 1)
                            assert 0 < z < t + i + 1
                        assert z == (x << b) + e
                        row.append(a[z])
                    images.append(row)
                for u in range(1 << b):
                    for v in range(1 << b):
                        if u == v:
                            continue
                        out = defaultdict(list)
                        for (p, y), w in Counter(zip(images[u], images[v])).items():
                            if w >= R:
                                out[p].append(y)
                        # The opposite orientation is checked as its own run.
                        seen = {0}
                        queue = [0]
                        for p in queue:
                            for y in out[p]:
                                if y not in seen:
                                    queue.append(y)
                                    seen.add(y)
                        assert seen == vertices, (m, b, q, R, r, u, v)
                        runs += 1
            print("all input graphs", m, "vertices", len(vertices),
                  "b,q,R", b, q, R, "directed checks", runs)


def check_triples(cap=196):
    counts = Counter()
    rng = Random(177356)
    for k in range(2, cap+1):
        n = 8*k+7
        m = 2*n
        A = [4*j for j in range(2*k+2)]
        B = [x+1 for x in A]
        C = [x+3 for x in A[:-1]]
        real = set(A+B+C)
        edges = defaultdict(set)
        for h in (1, 2, 3):
            s = m-h
            a = image_table(s, m)
            assert all(x % 2 == 0 for x in a)
            a = [x//2 for x in a]
            if h == 3:
                assert real == set(a)
            for r, p in enumerate(a):
                if h == 1:
                    expected = r % n
                elif h == 2:
                    expected = (2*r + (2*r >= 2*n-1)) % n
                else:
                    y = r % (n-1)
                    expected = (4*y + (y >= 4*k+4)) % n
                assert p == expected
                counts["terminal values"] += 1
                for d in (1, -1):
                    if d == 1:
                        if not (2 <= r < s-2 and (r+s) % 4 == 0):
                            continue
                        x = (s+r)//4
                    else:
                        if not (3 <= r < s and (r+2*s-2) % 4 == 0):
                            continue
                        x = (2*s-2+r)//4
                    assert 0 < x < s-2
                    b1, y = divmod(2*x, s-1)
                    b2, z = divmod(2*y, s)
                    assert z == r and (b1, b2) == ((0, 1) if d == 1 else (1, 0))
                    D = 2*x-s
                    blank = 2*D
                    result = 2*blank - s*(2*b1-1)
                    assert abs(blank) < s-1 and result == 2*(r+d)-s-2
                    edges[d, h].add((p, a[r+d]))
                    counts["two-bit shifts"] += 1

        def use(d, h, x, y):
            assert (x, y) in edges[d, h], (k, d, h, x, y)
            counts["listed edges"] += 1

        for j in range(2*k+1):
            use(1, 1, C[j], A[j+1])
            use(1, 1, A[j], B[j])
            use(-1, 1, A[j+1], C[j])
        for i in range(k+1):
            use(1, 2, B[2*i], C[2*i])
        for j in range(3, 2*k, 2):
            use(1, 3, A[j], A[j+1])
        for j in range(1, 2*k, 2):
            use(1, 3, B[j], B[j+1])
        use(1, 3, A[2*k], A[0])
        use(1, 3, A[-1], B[0])
        use(1, 3, B[-1], C[0])
        for j in range(2*k+2):
            use(-1, 1, B[j], A[j])
        for j in range(1, 2*k, 2):
            use(-1, 2, C[j], B[j])
        for j in range(1, 2*k+1):
            use(-1, 3, A[j], A[j-1])
        for j in range(2, 2*k+1, 2):
            use(-1, 3, C[j], C[j-1])
        use(-1, 3, C[0], B[-1])

        for d in (1, -1):
            back = defaultdict(set)
            for h in range(1, 4):
                for x, y in edges[d, h]:
                    back[y].add(x)
            seen = {0}
            queue = [0]
            for x in queue:
                for y in back[x]:
                    if y not in seen:
                        seen.add(y)
                        queue.append(y)
            assert real <= seen
            counts["reverse searches"] += 1
            for _ in range(4):
                g = [0] + [rng.randrange(2) for i in range(n-1)]
                defects = sum(g[x] > g[y] for h in range(1, 4) for x, y in edges[d, h])
                variation = sum(g[x] != g[y] for x, y in zip(A, A[1:]))
                assert variation <= 2*defects + (4 if d == 1 else 2)
                assert not any(g[x] for x in real) or defects
                counts["colour tests"] += 1
    print("triples k=2..", cap, dict(counts))


if __name__ == "__main__":
    check_input_graph()
    check_triples()
    print("OK")
