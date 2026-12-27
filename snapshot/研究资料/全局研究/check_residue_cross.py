"""Integer counts of actual ordered merger pairs plus exact Fourier splitting."""
from collections import defaultdict, Counter
from itertools import product
from random import Random
from functools import lru_cache


def F(s, x):
    return sum((s-i) << i for i in range(x.bit_length()) if x >> i & 1)


def direct(t, j, k, q):
    buckets = defaultdict(list)
    for r in range(1, t+1):
        z, x = r, 0
        for m in range(t+1, t+j+1):
            b, z = divmod(2*z, m)
            x = 2*x+b
        buckets[z].append((x, r))
    return Counter((a%q, b%q, x >> k, y >> k) for row in buckets.values()
                   for (x, a), (y, b) in product(row, row) if (x-y)%2)


def actual():
    tests = terms = 0
    for t in (33, 45, 62, 80, 126, 217, 249):
        for j in range(2, 10):
            s = t+j
            k = (j+1)//2
            for q in (1, 3, 4, 6, 7, 8, 12, 15):
                # Full two-word congruence, retaining all true endpoints
                U = q << j
                bins = defaultdict(list)
                for x in range(1 << j):
                    f = F(s, x)
                    for z in range((-f) % (1 << j), s, 1 << j):
                        a = (f+z) >> j
                        assert 0 <= a % q < q and (f+z-(a%q << j))%U == 0
                        if not 1 <= a <= t:
                            continue
                        old = z
                        for i in range(j):
                            value = old + (s-i)*(x >> i & 1)
                            assert value % 2 == 0
                            old = value//2
                            if i+1 < j and old >= s-i-1:
                                break
                        else:
                            assert old == a
                            bins[z].append((x,a,f))
                tally = Counter()
                for row in bins.values():
                    for (x,a,f),(y,b,v) in product(row,row):
                        assert (f-v-(a%q-b%q)*(1<<j)) % U == 0
                        if (x-y)%2:
                            tally[a%q,b%q,x>>k,y>>k] += 1
                assert tally == direct(t,j,k,q)
                terms += tally.total()
                tests += 1
    print("Integer tables by both residues and both leading words", tests,
          "ordered pairs", terms)


# Exact character arithmetic for the untruncated individual Fourier terms.
P = 2013265921


@lru_cache(None)
def roots(order):
    assert (P-1)%order == 0
    z = pow(31, (P-1)//order, P)
    row = [1]
    for i in range(1, order):
        row.append(row[-1]*z%P)
    assert len(set(row)) == order and row[-1]*z%P == 1
    return row


def fourier():
    rand = Random(177356)
    cases = 0
    for j in range(3, 10):
        for q in (1, 2, 3, 5, 6, 8, 10, 12, 15):
            for h in (0, 1, -2, 7):
                s = rand.randrange(64, 3000)
                c1, c2 = rand.randrange(q), rand.randrange(q)
                k = (j+1)//2
                g = j-k
                U, J = q << j, q << g
                chi, key = roots(U), roots(J)
                a, b = [[rand.randrange(-7, 8) for _ in range(1 << g)] for _ in range(2)]
                buckets = defaultdict(list)
                for x in range(1 << j):
                    buckets[F(s, x) % U].append(x)
                direct_sum = 0
                delta = (c1-c2) << j
                for f, xs in buckets.items():
                    for x in xs:
                        for y in buckets.get((f-delta)%U, ()):
                            if (x-y)%2:
                                direct_sum += (a[x>>k] * b[y>>k]
                                               * chi[(h*(f-(c1 << j)))%U])
                low = defaultdict(list)
                for x in range(1 << k):
                    low[F(s,x)%(1<<k)].append(x)
                pieces = [(F(s,u), (F(s,u)-F(s,v))>>k) for vs in low.values()
                          for u, v in product(vs,vs) if (u-v)%2]
                high = [F(s-k,x) for x in range(1 << g)]
                total = 0
                for l in range(J):
                    L = sum(key[l*w%J]*chi[h*f%U] for f,w in pieces) % P
                    A = sum(w*key[(l+h)*f%J] for w,f in zip(a,high)) % P
                    B = sum(w*key[(-l*f)%J] for w,f in zip(b,high)) % P
                    phase = chi[(-l*delta-h*(c1<<j))%U]
                    total += L*A*B*phase
                assert (total-J*direct_sum)%P == 0
                cases += 1
    print("Fourier terms checked by exact character sums", cases)


if __name__ == "__main__":
    actual()
    fourier()
    print("OK")
