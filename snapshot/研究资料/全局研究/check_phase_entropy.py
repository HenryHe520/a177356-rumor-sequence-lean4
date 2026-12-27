"""Check the finite entropy inequalities (4)--(7) for strongly coupled binary words."""
from math import log
import numpy as np


def xlog(x):
    a = x[x > 0]
    return (a * np.log2(a)).sum()


def block_ent(count):
    return np.log2(count.sum()) - xlog(count)/count.sum()


def mutual_lowbit(target, keys):
    # target conditioned on keys and its value mod target_high.
    table = np.unique(keys*2+target, return_counts=True)[1]
    part = np.unique(keys, return_counts=True)[1]
    return 1.0 - block_ent(table) + block_ent(part)


def check(L, mode, ks):
    rng = np.random.default_rng(2045+L)
    n = 1 << L
    s = np.arange(n, dtype=np.int64)
    inv = np.array([pow(i,-1,n) if i&1 else 0 for i in range(n)],dtype=np.int64)
    w = np.zeros(n, dtype=np.int64)
    for j in range(L):
        w[1<<j:2<<j] = w[:1<<j]+(j<<j)
    # Include nonstationary assignments: finite (6) and (7) do not need stationarity.
    if mode == 'stationary':
        letters = rng.integers(2,size=n)
        b = sum(letters[s-j] << j for j in range(L))
    elif mode == 'bitcopy':
        b = s
    else:
        b = rng.permutation(n)
    mask = n-1
    counts = np.zeros(n,dtype=np.int64)
    for h in range(0,n//2,128):
        x = ((1-b[:,None])&1) + (np.arange(h,min(h+128,n//2))<<1)
        t = ((w[x]-w[b,None])*inv[(x-b[:,None])&mask]-s[:,None])&mask
        counts += np.bincount(t.ravel(), minlength=n)
    assert counts.sum() == n*n//2
    for k in ks:
        q = 1 << k
        # (4), at full enumeration. counts_* divided by n/q gives density.
        ts = np.zeros(n,dtype=np.int64)
        for j in range(0,n//q,128):
            x = ((b[:,None]&(q-1))^1) + (np.arange(j,min(j+128,n//q))<<k)
            t = ((w[x]-w[b,None])*inv[(x-b[:,None])&mask]-s[:,None])&mask
            assert np.all(((t + s[:,None])&(q-1)) == 0)
            ts += np.bincount(t.ravel(), minlength=n)
        assert np.all(ts <= counts)
        assert np.all(ts.reshape(-1,q).sum(axis=0) == (n//q)**2)
        H = float(k)
        weighted = cost = peak = 0.0
        for l in range(k+1,L+1):
            m = 1 << l
            H2 = block_ent(ts.reshape(-1,m).sum(axis=0))
            loss = 1-H2+H
            H = H2
            y = s>>(l-1)&1
            keys = ((s&(m//2-1)) << l) + (b&((m-q)|1))
            informative = mutual_lowbit(y,keys)
            bound = 1.0
            for d in range(1,min(k,l-k)+1):
                u = s[:1<<d]
                vals = ((l-d)*u+w[u])&((1<<d)-1)
                cs = np.bincount(vals,minlength=1<<d)
                rows = cs.reshape(2,-1).sum(axis=0)
                alpha = 1-block_ent(cs)+block_ent(rows)
                eta = min(1,2*log(2)*alpha)
                assert eta <= bound+1e-10
                bound = eta
                assert loss <= eta*informative + 1e-10
            weighted += bound*informative
            cost += informative
            peak = max(peak, loss)
        assert L-H <= weighted+1e-10
        print(L, mode, k, f'{L-H:.6f} {weighted:.6f} {cost:.6f} {peak:.6f}')


if __name__ == '__main__':
    print('L model k entropy_deficit weighted_upper plain_upper largest_step')
    for L in (7,10,12):
        for mode in ('stationary','bitcopy','permutation'):
            check(L,mode,[1,2,L//2,L-2])
    print('all low-bit, domination, and digit entropy checks passed')
