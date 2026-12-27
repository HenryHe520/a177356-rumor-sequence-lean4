"""Exact finite checks for the restricted histories and their conditioned second moments."""
import numpy as np


def weights(h):
    w = np.zeros(1<<h,dtype=np.int64)
    for j in range(h):
        w[1<<j:2<<j] = w[:1<<j] + (j<<j)
    return w


def Knum(s,m,w):
    # 2^m K_{s,m}
    a = np.arange(1<<m)
    cnt = np.bincount((s*a-w[:1<<m])&((1<<m)-1), minlength=1<<m)
    return int(cnt@cnt)


def test_kernel(maxh):
    checked = 0
    w = weights(maxh)
    for h in range(1,maxh+1):
        for s in range(1<<h):
            num = Knum(s,h,w)
            for j in range(h+1):
                assert num <= Knum(s,j,w) * Knum(s-j,h-j,w)
                checked += 1
    print('kernel product inequalities',checked)


def test_histories(m, count, rng):
    n = 1<<m
    w = weights(2*m)
    inv = np.array([pow(i,-1,n*n) if i%2 else 0 for i in range(n*n)],dtype=np.int64)
    k0 = np.array([Knum(s-m,m,w) for s in range(n)])
    groups = roots = tight = lifts = discarded = 0
    for i in range(count):
        a = int(rng.integers(n*n)) if i>=2 else (0 if i==0 else n*n-1)
        x = np.arange((1-a)&1,n*n,2,dtype=np.int64)
        # Choose an arbitrary subset of the low-m histories for each low phase.
        low = x[:n//2]
        include = rng.integers(2,size=n//2).astype(bool)
        include[low==((a%n)^1)] = True
        sel = np.tile(include,n)
        S = ((w[x[sel]]-w[a])*inv[(x[sel]-a)%(n*n)])%(n*n)
        r = np.bincount(S,minlength=n*n).reshape(n,n)
        T = ((w[low]-w[a])*inv[(low-a)%(n*n)])%n
        y = np.bincount(T[include],minlength=n)
        assert y[0]>=1
        assert np.array_equal(r.sum(axis=0), n*y)
        sec = (r*r).sum(axis=0)
        assert np.all(sec <= k0*y*y)
        assert np.all(sec[y==1]==k0[y==1])
        # Integer threshold chosen to exercise pruning at these small depths.
        cap = max(2, m)
        cut = np.where(r>cap,r,0)
        assert np.all(cap*cut.sum(axis=0)<=k0*y*y)
        for j in range(m,2*m):
            nc = np.bincount(S % (2<<j),minlength=2<<j)
            parent = np.bincount(S % (1<<j),minlength=1<<j)
            # Each prefix has been counted once for every completion of the full word.
            unit = 1<<(2*m-j-1)
            assert not (nc % unit).any() and not (parent % (2*unit)).any()
            assert np.array_equal((nc//unit).reshape(2,-1).sum(axis=0),2*(parent//(2*unit)))
        groups += (y>0).sum()
        roots += y.sum()
        tight += (y==1).sum()
        lifts += S.size
        discarded += cut.sum()
    print(m,count,groups,roots,tight,lifts,discarded)


if __name__ == '__main__':
    test_kernel(10)
    print('m words groups histories one_history_groups lifts above_cap')
    rgen = np.random.default_rng(451)
    for m in range(2,10):
        test_histories(m, max(8,256>>max(0,m-5)), rgen)
    print('all integer checks passed')
