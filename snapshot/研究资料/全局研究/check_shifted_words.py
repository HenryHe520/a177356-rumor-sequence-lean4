"""Integer tests of index conventions, conditional grids and common time shifts."""
from collections import Counter
from itertools import product
from random import Random


def bit(x, j):
    return (x >> (j-1)) & 1


def weighted(word):
    C = E = 0
    for i, a in enumerate(word, 1):
        C = 2*C + a
        E = 2*E + i*a
    return C, E


def exact_inverse():
    pairs = 0
    for k in range(1, 10):
        for word in product(range(2), repeat=k):
            images = set()
            steps = [weighted(word[:j]) for j in range(1, k+1)]
            for t in range(1 << k):
                z = t*t - 107
                start = z
                image = 0
                for j, (C, E) in enumerate(steps, 1):
                    z = 2*z - (t+j)*word[j-1]
                    y = 2*z - t - j
                    assert y == (start << (j+1)) - (2*C+1)*t - 2*E-j
                    image |= bit(y,j) << (j-1)
                images.add(image)
                pairs += 1
            assert len(images) == 1 << k
    print("triangular bijection input pairs", pairs)


def actual_paths():
    tested = 0
    for t in range(1, 81):
        for z in range(1, t+1):
            v = t+2-z
            C = E = 0
            start = z
            for d in range(1, 51):
                a = t+d
                b = int(2*z > a)
                z = 2*z-a*b
                v = 2*v-a*(1-b)
                assert z+v == a+2
                C = 2*C+b
                E = 2*E+d*b
                for j in [1, 3, 8, 21]:
                    lhs = bit(2*z-a, j+d)
                    rhs = bit((start << (d+1)) - (2*C+1)*t-2*E-d, j+d)
                    assert lhs == rhs
                    assert bit(z,j+d)==bit((start<<d)-C*t-E,j+d)
                    tested += 1
    print("strict positive paths and complements, reading tests", tested)


def conditional_grids():
    rnd = Random(7217756)
    words = repeated = 0
    for h in range(2, 6):
        n = 3*h+1
        for _ in range(12):
            data = []
            for i in range(3):
                j = 1+h+i*h
                c = rnd.randrange(1, 1<<j, 2)
                a = rnd.randrange(1<<j)
                data.append((j,c,a))
            hist = Counter()
            for u in range(1<<n):
                digits = []
                for j,c,a in data:
                    # Different admissible truncations at different positions.
                    v = (u >> (j-h-1)) << (j-h-1)
                    digits.append(((a-c*v) >> (j-h)) % (1<<h))
                hist[tuple(digits)] += 1
            assert len(hist)==1<<(3*h)
            assert set(hist.values()) == {2}
            words += 1<<n
    print("disjoint end blocks, full tuples checked", words)
    for K in range(3,10):
        Q=1<<K
        for l in [K, K+2, K+4]:
            for _ in range(30):
                c1,c2 = rnd.randrange(4*Q),rnd.randrange(4*Q)
                phi1,phi2 = rnd.randrange(1<<l),rnd.randrange(1<<l)
                t=rnd.randrange(1<<(l-K))
                a,b,c=(rnd.randrange(-6,7) for _ in range(3))
                slope=a-b*c1-c*c2
                hist=Counter()
                for i in range(Q):
                    u=t+(i<<(l-K))
                    hist[(a*u+b*(phi1-c1*u)+c*(phi2-c2*u))%(1<<l)] += 1
                from math import gcd
                size=Q//gcd(slope,Q)
                assert len(hist)==size and set(hist.values())=={Q//size}
                assert {x^(1<<(l-1)) for x in hist}==set(hist) if size>1 else len(hist)==1
                repeated += 1
    print("exact Fourier decisions on conditional grids", repeated)


if __name__=="__main__":
    exact_inverse()
    actual_paths()
    conditional_grids()
