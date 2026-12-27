"""Direct small checks for the sparse covariance theorem."""
import math
import numpy as np
from itertools import combinations


def valid(h):
    return [v for k in range(h//2+1) for v in combinations(range(3,h+1),k)
            if all(y>x+1 for x,y in zip(v,v[1:]))]


def main():
    cov = moments = tests = 0
    high = 0
    for h in range(2,10):
        d = 1 << h
        words = np.arange(d)
        odd = words[1::2]
        mu_stat = {v:0.0 for v in valid(h)}
        for s in range(d):
            a = sum((s-j)*((words>>j)&1)*(1<<j) for j in range(h))
            hist = np.bincount(a%d, minlength=d)
            small = np.bincount(a%(d//2),minlength=d//2)
            assert (small%2==0).all()
            R = hist - np.tile(small//2, 2)
            U = np.array([np.cos(np.pi*((s-h+i)*odd%(1<<i))/(1<<i))**2
                          for i in range(1,h+1)])
            w = np.prod(U,axis=0)
            spectrum = np.abs(np.fft.fft(R)/d)**2
            assert np.max(spectrum[::2]) < 1e-25
            assert np.max(abs(spectrum[1::2]-w)) < 1e-12
            cov += d
            for selection in mu_stat:
                mu_stat[selection] += (w*math.prod(U[i-1] for i in selection)).sum()/d
            tests += 1
        for selection, value in mu_stat.items():
            high = max(high, abs(value - (.75**len(selection))/2))
            moments += 1
    assert high < 1e-11
    print("complete phases", tests, "frequency values", cov)
    print("spaced products", moments, "max floating error", high)


if __name__ == "__main__":
    main()
