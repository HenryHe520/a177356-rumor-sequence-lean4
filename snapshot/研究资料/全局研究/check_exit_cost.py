"""Finite checks on directions, inverse powers and occupied digits. No asymptotic test."""
from fractions import Fraction as F
from math import gcd, prod
from itertools import product
from random import Random
from collections import Counter

def rho(p, q):
    # sum 2**(-j) {2**j x}
    acc = F(0)
    factor = F(1)
    seen = {}
    while p not in seen:
        seen[p] = acc, factor
        acc += factor*F(p,q)
        factor /= 2
        p = (2*p)%q
    before, init = seen[p]
    return before+(acc-before)/(1-factor/init)

def word(s, z, size):
    a, w = 0, 0
    for j in range(1,size+1):
        bit, z = divmod(2*z,s+j)
        assert bit in (0,1)
        a = 2*a+bit
        w = 2*w+j*bit
    return a, w, z

def cases():
    rng = Random(290)
    for q0 in range(3,112,2):
        for k in range(5):
            q = q0 << k
            for j in range(22):
                p = rng.randrange(1, q)
                if gcd(p,q) > 1:
                    continue
                v = q*rho(p,q)
                I = round(v)
                D = I-v
                if abs(D) >= F(1,8):
                    continue
                assert D != 0
                i = 0
                while abs(D)<F(1,8):
                    D *= 2
                    i += 1
                yield q0, k, q, p, I, D, i, (-pow(p,-1,q)*I)%q

def verify():
    counts = Counter()
    shifts = 0
    for q0, k, q, p, I, D, i, s0 in cases():
        counts[k] += 1
        n = 40
        N = 1 << n
        b = (N*q0).bit_length()-1
        ell = b+4
        u = n-5
        J = (N-s0+q-1)//q
        a0, rem = divmod(p << (k+i),q)
        y = F(rem,q)
        assert y.denominator == q0
        vy = rho(y.numerator, q0)
        for j in (J,J+1,J+N//(2*q),J+N//q-1):
            s = s0+q*j
            assert N<=s<2*N and (p*s+I)%q==0
            a, w, zm = word(s, (p*s+I)//q, k+i)
            m = s+k+i
            assert a==a0 and q0*(zm-m*y-vy)==D
            U, W, zf = word(m,zm,ell)
            assert U>>(ell-u)==int(y*(1<<u))
            x0=F(U,1<<ell)
            v0=F(W,1<<ell)
            G=D-q0*(v0-vy)+q0*ell*(x0-y)
            assert abs(G-D) < F(100*(n+q0),N)
            assert (y+G/(q0*(m+ell))-x0)*(1<<ell)==F(zf,m+ell)
            t, _, _ = word(m,zm,ell+n+20)
            x=F(t,1<<(ell+n+20))
            assert abs(x-y-D/(q0*(m+u)))<F(70,N*N)
            assert abs(x-y-G/(q0*(m+ell)))<F(3,N<<ell)
            shifts+=1
    print("reduced directions",sum(counts.values()),"by v2",dict(sorted(counts.items())))
    print("starts, exact deviation and final remainder",shifts)

    # Forward differences of a reciprocal, evaluated at rational arguments.
    rng=Random(23)
    ntests=0
    for r in range(2,11):
        for rep in range(80):
            t=rng.randrange(200,9001)
            h=[rng.randrange(1,13) for _ in range(r)]
            val=sum(F((-1)**(r-sum(bits)), t+sum(a*b for a,b in zip(bits,h)))
                    for bits in product(range(2),repeat=r))
            a=prod(range(1,r+1))*prod(h)
            assert F(a,(t+sum(h))**(r+1))<=val*(-1)**r<=F(a,t**(r+1))
            ntests+=1
    print("finite differences",ntests)

def table():
    n=20
    N=1<<n
    for even in (False,True):
        q0,k,q,p,I,D,i,s0=next(row for row in cases() if (row[1]>0)==even and 27<=row[2]<=80)
        b=(N*q0).bit_length()-1
        off=(0,6,12,17,21,27,40)
        hist=[Counter() for r in off]
        for s in range(N+(s0-N)%q,2*N,q):
            a, w, z=word(s,(p*s+I)//q,k+i)
            t=word(s+k+i,z,b+max(off)+6)[0]
            for j,r in enumerate(off):
                hist[j][(t>>(max(off)-r))&63]+=1
        print("direction",p,q,"N",N,"total",sum(hist[0].values()),"i",i)
        print("r, occupied 6-bit words, min, max (separate starts)")
        for r,c in zip(off,hist):
            print(r,len(c),min(c.values()),max(c.values()))

if __name__=="__main__":
    verify()
    table()
