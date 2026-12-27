"""Joint grid counts and exact rational interval tests for the local lattice argument."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
from random import Random
import numpy as np

H = 96
X = 1 << H
Q = X*X

@lru_cache(maxsize=10000)
def tails(m,r):
    x = s = 0
    for i in range(m+1,m+1+H):
        bit = int(2*r>i+1)
        s = 4*s+bit*(4*r-i-2)
        x = 2*x+bit
        r = 2*r-i*bit
    # True tails are in [x,x+1]/X, [s,s+2*(m+H+1)]/Q.
    return x,s

def table(d):
    N = 4**d
    count = np.zeros(N*N,dtype=np.int64)
    refined = 0
    h = 24
    for start in range(N,2*N,64):
        s0 = np.arange(start,min(start+64,2*N),dtype=np.int64)
        m = np.repeat(s0,s0+1)
        r = np.arange(1,len(m)+1)-np.repeat(np.cumsum(s0+1)-s0-1,s0+1)
        initial = r
        x = np.zeros_like(r)
        s = np.zeros_like(r)
        for step in range(1,h+1):
            i = m+step
            b = 2*r > i+1
            s = s*4+b*(4*r-i-2)
            x = x*2+b
            r = 2*r-i*b
        shift = 2*h-2*d
        a = x >> (h-2*d)
        z = s >> shift
        for j in np.flatnonzero(z != ((s+2*(m+h+1)) >> shift)):
            mm = int(m[j])
            xx,ss = tails(mm,int(initial[j]))
            z[j] = ss*N//Q
            assert z[j] == (ss+2*(mm+H+1))*N//Q
            refined += 1
        count += np.bincount(a*N+z%N,minlength=N*N)
    assert count.sum() == N*(3*N+1)//2
    p = count[count>0].astype(float)
    entropy = -np.dot(p/p.sum(),np.log2(p/p.sum()))
    print("N=%4d states=%d cells=%d max=%d mean=%.5f deficit=%.5f refined=%d" %
          (N,p.sum(),len(p),p.max(),(p@p)/p.sum(),4*d-entropy,refined))

def minvec(x,N,sup=False):
    cands = []
    for q in range(1,2*isqrt(N)+4):
        p = (q*x+X//2)//X
        e = abs(q*x-p*X)*N
        elow, ehigh = max(0,e-q*N),e+q*N
        if sup:
            lo,hi = max(q*X,elow),max(q*X,ehigh)
        else:
            lo,hi = (q*X)**2+elow**2,(q*X)**2+ehigh**2
        cands.append((lo,hi,q,p))
    cands.sort()
    lo,hi,q,p = cands[0]
    assert hi < cands[1][0] and gcd(q,p)==1
    assert hi < (2*isqrt(N)*X)**(1 if sup else 2)
    return q,p,hi

def investigate():
    rng = Random(177356)
    ctr = Counter()
    for N in [512,2048,8192,32768]:
        for _ in range(400):
            m = rng.randrange(N,2*N)
            r = rng.randrange(1,m+2)
            x,s = tails(m,r)
            q,p,h = minvec(x,N)
            length = N*Q//(4*h)
            if length:
                sign = 1 if m < N+N//2 else -1
                j = rng.randint(1,length)*sign
                t,y = m+j*q*q,r+j*p*q
                assert N<=t<2*N and 1<=y<=t+1
                xx,ss = tails(t,y)
                assert (abs(xx-x)+1)*N < X*64
                assert (abs(ss-s-j*p*p*Q)+4*(2*N+H+2))*N < 64*Q
                # An integral shear followed by basis reduction on the first column.
                b = (-pow(p,-1,q)) % q if q>1 else 0
                c = (1+p*b)//q
                assert q*c-p*b==1
                u,v,w=t-m,y-r,j*p*p
                assert c*c*u-2*c*b*v+b*b*w == j
                assert p*p*u-2*p*q*v+q*q*w == 0
                assert -c*p*u+(c*q+b*p)*v-b*q*w == 0
                ctr["constructed"] += 1
            q,p,h = minvec(x,N,True)
            if 16*h*h < N*Q:
                bit = int(2*r>m+2)
                xx,ss = tails(m+1,2*r-bit*(m+1))
                assert 0 <= xx-2*x+bit*X <= 1
                g = gcd(q,2)
                assert minvec(xx,N,True)[:2] == (q//g,(2*p-bit*q)//g)
                ctr["updates"] += 1
            ctr["directions"] += 1
    print(dict(ctr))

if __name__ == "__main__":
    for d in range(2,6):
        table(d)
    investigate()
    print("OK")
