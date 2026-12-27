"""Finite checks for backward L^p inequalities; all comparisons are integral."""
from functools import lru_cache
from random import Random


def counts(s, k):
    return residues(s%(1 << k),k)


@lru_cache(maxsize=4096)
def residues(s,k):
    M = 1 << k
    a = [0]*M
    for x in range(M):
        w = sum((s-i) << i for i in range(k) if x >> i & 1)
        a[w % M] += 1
    return a


def power(s,k,p):
    return sum(x**p for x in counts(s,k))


def blocks():
    cases = 0
    for m in range(1,10):
        for s in range(1 << m):
            for p in (2,3,4,7):
                f = power(s,m,p)
                for k in range(m+1):
                    assert f <= power(s,k,p)*power(s-k,m-k,p)
                    assert f >= power(s,k,p) << (m-k)
                    cases += 1
    print('block products and filtration tests', cases)


def finite_holders():
    rng = Random(177356)
    tests, steps, subsets = 0,0,0
    for n in range(2,12):
        N = 1 << n
        for _ in range(80):
            t = rng.randrange(N, 2*N)
            k = rng.randrange(1,n+1)
            e = [rng.randrange(4) for _ in range(k)]
            s = t+k
            hist = [0]*s
            for x in range(t):
                for m,a in enumerate(e,t+1):
                    x = (2*x+a)%m
                hist[x] += 1
                steps += k
            shift = sum(a << j for j,a in enumerate(reversed(e)))
            D = counts(s,k)
            assert all(w <= D[(shift-i)%(1 << k)] for i,w in enumerate(hist))
            tests += 1
            hist.sort(reverse=True)
            for p in (2,3,5,8):
                C = 4*N*power(s,k,p)
                total = 0
                for size,hits in enumerate(hist,1):
                    total += hits
                    # (total/(4N))^p <= D_p^p * (size/(4N))^(p-1)
                    assert (total**p << k) <= C*size**(p-1)
                    subsets += 1
    print('shifted inputs', tests, 'steps', steps, 'top subset checks', subsets)


def signs():
    edges, zeros = 0,0
    for m in range(5,600):
        for x in range(2-m,m-1):
            if x == 0:
                continue
            for sig in (-1,0,1):
                y = 2*x-m*sig
                if abs(y) < m:
                    a = x < 0
                    w = x+(m-1)*a
                    z = y+m*(y < 0)
                    assert 0 <= w < m-1 and z == (2*w+2*a)%m
                    edges += 1
                    zeros += y == 0
    print('signed transitions', edges, 'including zeros', zeros)


if __name__ == '__main__':
    blocks()
    finite_holders()
    signs()
