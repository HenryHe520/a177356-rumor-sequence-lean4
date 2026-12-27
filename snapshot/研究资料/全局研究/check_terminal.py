"""Integer validation of real histories and the endpoint energy decomposition."""
import numpy as np
from collections import Counter
from check_typical import F, W, X, G, H, direct_tables
stats = Counter()


def slopes(h, r):
    x = X[h][1::2]
    inv = np.array([pow(int(u), -1, 1 << h) for u in x])
    return ((W[h][1::2]-r)*inv) % (1 << h)


def true_histories():
    for h in range(1, H+1):
        N = 1 << h
        results = []
        for r in [0,1]:
            s = slopes(h,r)
            assert np.array_equal(s, slopes(h,2-r)[::-1])
            m = N+s
            start = (m*X[h][1::2]-W[h][1::2]+r) >> h
            assert np.all((start>=1) & (start<=m-h))
            assert list(m[start==m-h])==[2*N-2+r]
            actual = set()
            for stop in range(N,2*N):
                t = stop-h
                z = np.arange(1,t+1,dtype=np.int64)
                for step in range(t+1,stop):
                    z = 2*z % step
                hit = np.nonzero(2*z==stop+r)[0]+1
                actual.update((stop,int(y)) for y in hit)
                stats['true_state_events'] += t
            assert len(actual)==N//2
            assert actual==set(zip(m,start))
            hist = np.bincount(s,minlength=N)
            results.append((int(np.count_nonzero(hist)),int(hist@hist),int(hist.max())))
            stats['exact_trajectories'] += N//2
        print('h=%d (layers, sum_sq, max) zero=%s one=%s' % (h, results[0],results[1]))


def test_splits():
    # Normalize a pair's contribution to twice Psi_h.
    for h in range(4,H+1):
        n = (h+1)//2
        b = h-n
        d = max(2,b-1)   # a finite split; the formulas work for any d<=b
        m = 1 << h
        odd = X[h][1::2]
        x, y = odd[:,None], odd[None,:]
        maskplus = (x-y) % (1<<d) == 0
        maskminus = (x+y) % (1<<d) == 0
        assert not np.any(maskplus & maskminus)
        for r in [-8,-1,0,1,2,3,4,5,9,17,33]:
            a = slopes(h,r)
            delta = (a[:,None]-a[None,:]) % m
            psi = (delta==0).astype(np.int64)-(delta==m//2)
            hist = np.bincount(a)
            prev = np.bincount(slopes(h-1,r))
            assert psi.sum() == 2*int(hist@hist)-4*int(prev@prev)
            det = (W[h][x]-r)*y-(W[h][y]-r)*x
            assert np.array_equal(psi,(det%m==0).astype(np.int64)-(det%m==m//2))
            stats['determinant_pairs'] += psi.size
            u,v = x % (1 << n),y % (1 << n)
            sx,sy = x >> n,y >> n
            sig = a[:,None] % (1 << n)
            valid = (det % (1 << n))==0
            small = (W[h][u]-r)*v-(W[h][v]-r)*u
            high = u*F[b][(sig-n)%(1<<b),sy] - v*F[b][(sig-n)%(1<<b),sx]
            assert np.all((det-small-(high << n))[valid] % m == 0)
            stats['linearized_pairs'] += int(valid.sum())
            for rp, sign in [(r,1),(2-r,-1)]:
                y1 = sign*y % m
                diag = x==y1
                value = 2*int((r-rp)%m==0)-int((r-rp)%(m//2)==0)
                assert np.all(psi[diag]==value)
                for p in range(d,h):
                    inside = (x-y1)%(2 << p)==(1 << p)
                    if (r-rp) % (1 << p):
                        assert not np.any(psi[inside])
                        continue
                    j=h-p
                    C=(r-rp) >> p
                    S=(a[:,None]-p) % (1 << j)
                    X1=x >> p
                    Y1=y1 >> p
                    f=(F[j][S,Y1] - F[j][S,X1] - C) % (1 << j)
                    target=(f==0).astype(np.int64)-(f==(1 << (j-1)))
                    assert np.array_equal(psi[inside],target[inside])
                    stats['close_pair_checks'] += int(inside.sum())
                    if rp==r and j<=p:
                        if j==1:
                            gdiff=G[1]-1
                        else:
                            gdiff=G[j]-2*np.tile(G[j-1],2)
                        assert int(psi[inside].sum())*(1<<j)==2*int(gdiff[S].sum())
                        stats['period_increment_sums'] += 1


if __name__=='__main__':
    direct_tables()
    true_histories()
    test_splits()
    for name, number in sorted(stats.items()):
        print(name, number)
    print('all integer checks passed')
