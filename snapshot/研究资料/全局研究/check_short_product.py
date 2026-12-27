"""Finite checks of the short product lower-tail argument.

Class counts, signs, and normalization of the Fourier test are checked as
integers. The product, logarithms, and Jensen are checked with float64.
"""
from collections import Counter
import numpy as np
from check_typical import F, G, H, L, P, V, W, X, direct_tables

counts = Counter()
err = Counter()


def close(name, a, b, tol=1.e-8):
    e = np.max(np.abs(a-b))
    err[name] = max(err[name], float(e))
    assert e < tol, (name, e)


def check_products(J):
    q = 1 << J
    odd = X[J][1::2]
    factors = []
    logs = []
    tvnorm = []
    valid = np.ones(q, dtype=bool)
    for i in range(1,J+1):
        m = 1 << i
        grid = 2*np.cos(np.pi*X[i]/m)**2
        grid[m//2] = 0
        tab = np.log2(np.where(grid==0,1,grid))
        norm = np.abs(np.fft.fft(tab)).sum()/m
        assert norm < 10*i
        tvnorm.append(norm)
        arg = (X[J][:,None]-J+i)*odd[None,:] % m
        factors.append(grid[arg])
        logs.append(tab[arg])
    full = np.prod(factors,axis=0)
    close('variance', full.mean(1)*q, 2*V[J])
    counts['variance_values'] += q
    diff = G[J]-2*np.tile(G[J-1],2)
    assert np.array_equal(diff,V[J]-2*np.roll(np.tile(V[J-1],2),1))
    counts['shifted_increments'] += q

    for d in range(1,J):
        n = J-d
        t = 1 << n
        B = np.prod(factors[d:],axis=0)
        Q = np.prod(factors[:d],axis=0)
        D = np.sum(logs[:d],axis=0)
        valid &= (X[J]-J+d) % (1 << d) != 1 << (d-1)
        assert 4*valid.sum() >= q
        assert np.array_equal(valid, Q.min(1)>0)
        assert np.min(D[valid].mean(1)) >= -d-1.e-9
        assert np.abs(((B-1)*D).mean(1)).mean() <= n*sum(tvnorm[:d])/(1<<d) + 1.e-9
        base = B.mean(1)
        good = valid & (np.abs(base-1) <= 1/(2*d)) & (np.abs(((B-1)*D).mean(1)) <= 1)
        assert np.all((V[J][good] << (d+5)) >= q)
        counts['usable_phases'] += int(valid.sum())
        counts['retained_phases'] += int(good.sum())
        ok = valid & (base > 1.e-8)
        jensen = base[ok]*2**((B[ok]*D[ok]).mean(1)/base[ok])
        assert np.min(2*V[J][ok]/q-jensen,initial=0)>-1.e-8
        counts['jensen'] += int(ok.sum())

        # A direct calculation using the raw first n digits, modulo 2^J.
        fs = (X[J][:, None]*X[n][None, :] - W[n]) % q
        cnt = np.array([np.bincount(row, minlength=q) for row in fs])
        corr = np.fft.ifft(np.abs(np.fft.fft(cnt,axis=1))**2,axis=1).real
        close('correlation_roundoff',corr,corr.round())
        corr = corr.round().astype(np.int64)
        corr[:,0] -= t
        assert corr.min() >= 0
        if J<=7:
            direct = np.array([np.bincount(((row[:,None]-row[None,:])%q).ravel(),
                                            minlength=q) for row in fs])
            direct[:,0] -= t
            assert np.array_equal(corr,direct)
            counts['direct_pair_values'] += q*t*t
        for i in range(1,d+1):
            # Simultaneous checks for all m through all residues of xi mod 2^i.
            m = 1 << i
            phase = ((X[J][:,None]-J+i)*odd[None,:]) % m
            tmp = np.zeros((q,m))
            np.add.at(tmp,(X[J][:,None],phase),B-1)
            trans = np.fft.ifft(tmp,axis=1)*m*t/(q//2)
            freq = (((X[J][:,None]-J+i) * X[i][None,:]) << (J-i)) % q
            pos = corr[X[J][:,None],(-freq) % q]
            neg = corr[X[J][:,None],(q//2-freq) % q]
            # Odd frequencies project to the signed difference of two residues.
            close('angular_test',trans,pos-neg)
            assert np.all((pos+neg).sum(0)*(1<<d)==q*n*t)
            assert np.all(np.abs(pos-neg).sum(0)*(1<<d)<=q*n*t)
            counts['angular_absolute_bounds'] += m
            counts['signed_fourier_terms'] += q*m


if __name__=='__main__':
    direct_tables()
    for j in range(2,H+1):
        check_products(j)
    for name,val in sorted(counts.items()):
        print(name, val)
    for name,val in sorted(err.items()):
        print('max_float_error', name, '%.3g' % val)
    print('all checks passed')
