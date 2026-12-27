"""Check the last differing digit identity and the sliding-window counts."""
import numpy as np
from collections import Counter
from functools import cache


@cache
def row(s, j):
    f = [0]
    for r in range(j):
        f += [x + (s-r)*(1<<r) for x in f]
    same = [Counter(x % (1<<j) for x in f[b::2]) for b in range(2)]
    return [(same[1-(a & 1)][x % (1<<j)], sum(c[x % (1<<j)] for c in same))
            for a, x in enumerate(f)]


def formal():
    tests = 0
    for j in range(1,10):
        for s in range(1<<j):
            for a,(z,total) in enumerate(row(s,j)):
                prefix = row((s-1) % (1<<(j-1)),j-1)[a >> 1][1] if j>1 else 1
                assert total-prefix == z
                if z and j>1:
                    assert row(s % (1<<(j-1)),j-1)[a % (1<<(j-1))][0]
                tests += 1
    print("formal phase-word pairs", tests)


def actual(n, start, z):
    H = 4*n
    k = n//2
    last = start+4*H+n
    ref = {start:z}
    wt = {start:0}
    for s in range(start+1,last+1):
        b,z = divmod(2*z,s)
        if not z:
            return (0,)*6
        ref[s] = z
        wt[s] = (2*wt[s-1]+b) % (1<<n)
    first = Counter()
    roots = 0
    for s in range(start,start+4*H+1):
        r = np.arange(1,s,dtype=np.int64)
        r[ref[s]-1] = 0
        roots += s-2
        for j in range(1,n+1):
            r = (2*r) % (s+j)
            match = r == ref[s+j]
            first[s,j] = int(np.count_nonzero(match))
            r[match] = 0
    good, cells, windows, bad, sumT = 0,0,0,0,0
    for t in range(start,start+2*H):
        ends = range(t+H+1,t+2*H+1)
        if min(i+2-ref[i] for i in ends) <= (2<<n):
            continue
        good += 1
        T = Counter()
        for i in ends:
            for j in range(1,n+1):
                count = row(i % (1<<j),j)[wt[i] % (1<<j)][0]
                assert count == first[i-j,j]
                T[j] += count
                cells += 1
        sumT += sum(T[j] for j in range(k+1,n+1))
        for R in range(1,k+1):
            for m in range(1,R+1):
                hit = 0
                for u in range(t+H,t+2*H-2*R+1):
                    windows += 1
                    hit += any(first[s,j] for s in range(u,u+R+1) for j in range(m,R+1))
                assert hit <= (2*R-m+1)*T[m]
                bad += hit
    assert sumT <= H*sum(c for (s,j),c in first.items() if j>k)
    return roots,good,cells,windows,bad,sumT


if __name__ == "__main__":
    formal()
    print("n roots valid-windows cells subwindows hits late-mass")
    for n in range(3,9):
        start = (32<<n)+67
        tests = [actual(n,start,z) for z in (1,5,19,start//3,start-3)]
        print(n,*map(sum,zip(*tests)))
