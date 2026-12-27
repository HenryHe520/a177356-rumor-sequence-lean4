"""Finite checks of the dyadic difference frequencies and threshold construction."""
from itertools import product
from math import isqrt
import numpy as np

def weight(h):
    a = np.arange(1 << h, dtype=np.int64)
    return sum(i * (a & (1 << i)) for i in range(h))

def pairs(s, h, W):
    # Split each (s x-W(x)) residue by parity of x before taking products.
    q = 1 << h
    a = np.arange(q, dtype=np.int64)
    f = s * a - W[:q]
    order = np.argsort(f % q)
    c = np.bincount(f[order[order % 2 == 0]] % q, minlength=q)
    d = np.bincount(f[order[order % 2 != 0]] % q, minlength=q)
    size = int(c @ d)
    even = order[order % 2 == 0]
    odd = order[order % 2 != 0]
    x = np.repeat(even, d[f[even] % q])
    lengths = np.repeat(d, c)
    ix = np.repeat(np.repeat(np.cumsum(d)-d, c)-np.cumsum(lengths)+lengths,
                   lengths) + np.arange(size)
    y = odd[ix]
    assert np.all((f[x] - f[y]) % q == 0)
    return np.r_[x,y], np.r_[y,x], np.r_[f[x]-f[y],f[y]-f[x]] // q

def signed():
    # The pair (ordinary sum, weighted sum) fixes all but the top sign.
    total = 0
    for h in range(1, 11):
        q = 1 << h
        seen = {}
        for u in product((-1,0,1), repeat=h):
            x = sum(z << j for j,z in enumerate(u))
            y = sum(j * (z << j) for j,z in enumerate(u))
            key = (x % q, y % q)
            assert seen.setdefault(key, u[:-1]) == u[:-1]
            total += 1
    print("signed blocks", total)

def compare():
    rng = np.random.default_rng(356)
    W = weight(14)
    trials = 0
    for h in range(3,15):
        for _ in range(25):
            s = int(rng.integers(1 << h)) + (1 << h)
            g = int(rng.integers(1, (h+1)//2))
            k = h - g
            q = 1 << g
            x,y,d = pairs(s,h,W)
            u,v,D = pairs(s,k,W)
            counts = np.bincount(D % q, minlength=q)
            y0 = (s-k) * np.arange(q) - W[:q]
            joint = np.bincount((x >> k) * q + (y >> k), minlength=q*q).reshape(q,q)
            assert np.array_equal(joint, counts[(y0[None,:]-y0[:,None]) % q])
            a = rng.choice([-1,1],q)
            b = rng.choice([-1,1],q)
            aa = np.bincount(y0 % q, weights=a, minlength=q)
            bb = np.bincount(y0 % q, weights=b, minlength=q)
            test = (np.fft.fft(counts)*np.fft.fft(aa)*np.fft.fft(bb).conj()).sum()
            assert abs(test / q - (a @ joint @ b)) < 1e-7
            _,_,d1 = pairs(s+(1<<k),k,W)
            assert np.array_equal(d1,D+u-v)
            trials += 1
    print("joint tables, Fourier identity and shift", trials)

def true_rows():
    total = 0
    for h in range(3,13):
        Q = 1 << h
        W = weight(h)
        assert np.all(W[1:]-W[:-1] == 2 * (np.arange(1,Q) & -np.arange(1,Q)) - 2)
        for off in [0,1,8,157,391]:
            t = 8*Q+off
            s = t+h
            m0 = isqrt(Q//h)
            m = min(range(1,m0+1), key=lambda i: min(i*s % Q, -i*s % Q))
            r = np.arange(1,t+1,dtype=np.int64)
            X = np.zeros_like(r)
            z = r.copy()
            for i in range(t+1,s+1):
                bit,z = np.divmod(2*z,i)
                X = X*2 + bit
            assert np.all(np.diff(X) >= 0)
            assert np.array_equal(Q*r,s*X-W[X]+z)
            p = -m*z % Q
            assert np.array_equal(p,m*(s*X-W[X]) % Q)
            dx = np.diff(p) % Q
            variation = int(np.minimum(dx,Q-dx).sum())
            assert variation*m0 <= Q*Q + m*int(W[-1])*m0
            ok = z <= Q*((s-Q)//Q)
            keep = ok & (z>0)
            assert np.all(np.bincount(X[keep],minlength=Q) == ((s-Q)//Q))
            total += t
    print("starting values, phase and variation",total)

def show():
    print("H   s       m    share   switches  switches/sqrt(Q)")
    for h in range(10, 22, 2):
        Q = 1 << h
        s = 9*Q + (Q//7) + isqrt(19*Q) + 357
        W = weight(h)
        a = np.arange(Q,dtype=np.int64)
        M = isqrt(Q//h)
        m = min(range(1,M+1), key=lambda i: min(i*s%Q,-i*s%Q))
        p = m*(s*a-W) % Q
        # Try a median arc; its crossings need not minimize D.
        c = np.partition(p, Q//2)[Q//2]
        color = p < c
        d = int(np.count_nonzero(color[1:] != color[:-1]))
        print(h,s,m,"%.4f"%color.mean(),d,"%.4f"%(d/Q**0.5))
    print("table uses uniform H-bit words only")

if __name__ == "__main__":
    signed()
    compare()
    true_rows()
    show()
    print("OK")
