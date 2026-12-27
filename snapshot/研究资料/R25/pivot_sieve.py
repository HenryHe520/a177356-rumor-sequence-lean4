"""Exact parity defects at M = q*2**i, n=M-i (q odd, i even).
Standard Python 3. No floats, no external data. See report_round25.md.
"""
from argparse import ArgumentParser
import json


def lift(values, level):
    # Only even numerators lift. Coincident states count just once.
    if level & 1:
        return {(a + (a & 1)*level) // 2 for a in values}
    lo = {a // 2 for a in values if not a & 1}
    return lo | {x + level//2 for x in lo}


def scan(limit):
    # A at depth l contains (W_l-2)/2**l when integral.
    a = {-1}
    boundary, interior = {}, {}
    defects = {}
    peak = 0
    for l in range(1, limit):
        i = l + 1
        a = lift(a, l)
        for d in list(boundary):
            b = lift(boundary[d], l)
            g = lift(interior[d], l)
            # States shared with an interior tape stay covered forever.
            b -= g
            if not b:
                del boundary[d], interior[d]
                continue
            boundary[d], interior[d] = b, g
        if i % 2:
            continue
        boundary[i] = {i}
        interior[i] = {u+2 for u in a if u+2 < i}
        peak = max(peak, len(boundary))
        for d,b in boundary.items():
            if not interior[d] and all(u % 2 == 0 for u in b):
                defects[i,d] = sorted(b)
    return defects, peak


def real_preimages(n, t, r):
    """Direct genuine reverse recurrence, no pivot assumptions."""
    if not 0 <= r < t:
        return set()
    p = {r}
    for m in range(t, n, -1):
        p = {(x+m*b)//2 for x in p for b in (0,1)
             if (x+m*b)%2 == 0 and (x+m*b)//2 < m-1}
        if not p:
            break
    return p


def predicted(defects, i, q):
    m = q << i
    return {m+2-(2 << d) for h,d in defects if h == i and (q > 1 or d < i)}


def direct(n, i):
    even = set(range(0, n, 2))
    odd = set(range(1, n, 2))
    for t in range(n+1,n+i+1):
        even = {2*x%t for x in even}
        odd = {2*x%t for x in odd}
    return odd-even


def test(defects, limit):
    # Compare actual images including all strict seeds, not just the candidates.
    rows = seeds = 0
    for i in range(2, min(limit,16)+1, 2):
        for q in range(1, 20, 2):
            n = (q<<i)-i
            if n < 4:
                continue
            assert direct(n,i) == predicted(defects,i,q), (n,i,q)
            rows += 1
            seeds += n
    # Independently test the whole exceptional list for each i up to 100,
    # and the actual positive defects at very large layers.
    comparisons = 0
    for i in range(2,min(limit,100)+1,2):
        for q in (1,3,7):
            m = q<<i
            if m-i < 4:
                continue
            found = set()
            for d in range(2,i+1,2):
                r = m+2-(2<<d)
                p = real_preimages(m-i,m,r)
                if p and all(y%2 == 1 for y in p):
                    found.add(r)
                comparisons += 1
            assert found == predicted(defects,i,q), (i,q,found)
    for i,d in defects:
        for q in (1,3):
            m = q << i
            if d==i and q==1:
                continue
            r = m+2-(2<<d)
            p = real_preimages(m-i,m,r)
            assert p and all(x%2 for x in p), (i,d,q)
            assert len(p) == len(defects[i,d]), (i,d,q,len(p))
            comparisons += 1
    return dict(full_rows=rows, strict_seeds=seeds, reverse_cases=comparisons)


def delay_example():
    i,q,d = 10,1,2
    t = q << i
    n = t-i
    r = t+2-(2<<d)
    seeds = sorted(real_preimages(n,t,r))
    assert seeds and all(x%2 for x in seeds)
    other = {y:y for y in range(0,n,2)}
    x = seeds[0]
    for k in range(1, 1_000_001):
        y = n+k
        other = {2*z%y:v for z,v in other.items()}
        x = 2*x%y
        if x in other:
            return dict(n=n, odd_seeds=seeds, endpoint=r, first_even_merge=k,
                        even_seed=other[x], common_value=x)
    raise AssertionError("merge not found within the allotted horizon")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--limit", type=int, default=2500)
    args = parser.parse_args()
    assert args.limit >= 10
    bad, peak = scan(args.limit)
    checks = test(bad,args.limit)
    result = dict(limit=args.limit, max_active_depths=peak,
                  bad=[dict(i=i,d=d,u=values) for (i,d),values in sorted(bad.items())],
                  checks=checks, example=delay_example())
    print(json.dumps(result, indent=2))
