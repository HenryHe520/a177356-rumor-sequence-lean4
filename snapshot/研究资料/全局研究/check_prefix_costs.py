"""Exact finite checks of the combinatorial steps. No asymptotic fit."""
from itertools import product
from random import Random


def records(values, level):
    suffix = best = 0
    winners = []
    for s in reversed(range(len(values))):
        suffix += level - values[s]
        if suffix > best:
            winners.append(s)
            best = suffix
    assert level * len(winners) >= suffix
    return winners


def select(segments):
    chosen = []
    for s, e, w, x in sorted(segments, key=lambda q:q[0]-q[1]):
        if any(s < b and a < e for a,b,_,_ in chosen):
            continue
        chosen.append((s,e,w,x))
    return chosen


def test_records():
    count = 0
    for v in product([0, 3, 5], repeat=10):
        assert records(v, 2) == [s for s in reversed(range(len(v)))
            if all(sum(v[s:t]) < 2*(t-s) for t in range(s+1,len(v)+1))]
        count += 1
    print("Peak test on all length-10 price patterns", count)


def test_cover():
    rng = Random(127)
    starts = length = inside = tested = 0
    for _ in range(1000):
        price = []
        for i in range(rng.randrange(4,40)):
            base = rng.choice([0,0,0,20,30])
            price += [base + rng.randrange(3) for j in range(rng.randrange(20,70))]
        sums = [0]
        for v in price:
            sums.append(sums[-1]+v)
        candidates = []
        for s in records(price, 12):
            t = rng.randrange(20,101)
            if s+2*t > len(price):
                continue
            x = rng.randrange((t+1)//2,2*t+1)
            w = rng.randrange(s,s+2*t-x+1)
            if sums[w+x]-sums[w] < 2*x:
                candidates.append((s,s+2*t,w,w+x))
        blocks = select(candidates)
        L = sum(e-s for s,e,_,_ in blocks)
        I = sum(x-w for _,_,w,x in blocks)
        assert 3*L >= len(candidates)
        assert 4*I >= L
        starts += len(candidates)
        length += L
        inside += I
        for _,_,w,x in blocks:
            for d in range(1,(x-w)//4+1):
                n = sum(sums[j+d]-sums[j] <= 8*d for j in range(w,x-d+1))
                assert 2*n >= x-w
                tested += 1
    print("Witness starts, selected total, low-price total, length tests",
          starts, length, inside, tested)


def prefix_arithmetic():
    rng = Random(20)
    count = 0
    for k in [50,100,400]:
        n, h, t = 10*k, k//10, 7*k//10
        l = 2*n-k
        for _ in range(500):
            C = [0]
            for j in range(1,2*n+1):
                C.append(min(C[-1]+rng.choice([1,1,5,16,22]),10*j))
            assert all(C[j+1] >= C[j]+1 for j in range(2*n))
            if C[l] < 10*l-20*k:
                assert C[l]+20*k <= 20*n-10*k
            assert 3*C[l]+20*k <= 60*n-10*k
            assert C[l]+C[2*n]-C[l+h] <= 20*n-h
            assert C[l+t] <= 20*n-3*k
            count += 1
    print("Piecewise costs with different local rates", count)


if __name__ == "__main__":
    test_records()
    test_cover()
    prefix_arithmetic()
