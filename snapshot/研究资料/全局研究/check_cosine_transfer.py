"""Exact upper certificate for the two-coordinate cosine transfer.
Only integer arithmetic and Fraction are used in the bound.
"""
from fractions import Fraction as F
from math import factorial
import numpy as np

def pi_lower():
    def atan_lower(q,n):
        return sum((-1)**i*F(1,(2*i+1)*q**(2*i+1)) for i in range(n))
    # Machin. Alternating sums, even and odd numbers of terms respectively.
    a=16*atan_lower(5,8)-4*atan_lower(239,3)
    assert F(31415926,10**7)<a<4
    return F(31415926,10**7)

def ceiling(f):
    return -(-f.numerator//f.denominator)

def weights(n,D):
    p=pi_lower()
    def bound(i):
        x=p*min(i,n-i-1)/n
        v=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(7))
        return ceiling(D*v)
    w=[bound(i) for i in range(n)]
    assert min(w)>0 and max(w)==D
    return np.array(w,dtype=np.int64)[:,None]

def transfer(n=512,steps=16):
    D=10**8
    assert 4*D*D+4*D<2**63
    m=n//2
    w=weights(n,D)
    a,b=np.indices((n,n),dtype=np.int32)
    l=(a+b)//2%m
    r=(a+b+1)//2%m
    q=b//2
    def upper(g):
        v=w*g
        p=v[:m,:m]+v[:m,m:]+v[m:,:m]+v[m:,m:]
        return np.maximum(p[l,q],p[r,q])
    # 4*D times the upper transfer. Scaling down with upward rounding
    # only constructs a test function. The final test is direct.
    g=np.full((n,n),D,dtype=np.int64)
    for i in range(steps):
        g=(upper(g)+4*D-1)//(4*D)
        assert 0<g.min()<=g.max()<=D
    u=upper(g)
    assert 10**4*int(u.max())<2**63 and 4*D*int(g.max())*6389<2**63
    gap=6389*4*D*g-10**4*u
    print("mesh steps min max residual",n,steps,g.min(),g.max(),gap.min(),flush=True)
    assert gap.min()>0
    assert 6389**500*2**323<10000**500
    assert 32**500>2**546*15**500
    assert F(1096,5096)>F(215,1000)
    print("upper 6389/10000, alpha>323/500, kappa>273/500, c>43/200",flush=True)

def audit():
    import itertools
    for h in range(1,7):
        Q=1<<h
        W=[sum(i*(x&(1<<i)) for i in range(h)) for x in range(Q)]
        for p,v in itertools.product(range(Q),repeat=2):
            assert W[p^v]+2*W[p&v]==W[p]+W[v]
            for beta,D in ((1,2),(3,5),(7,-3),(21,12)):
                a=beta*(W[p]*v+p*W[v])+D*p*v
                b=sum((p&(1<<j))*(beta*(W[v]+j*v)+D*v) for j in range(h))
                assert a==b
                u=(D*p+beta*W[p])%Q
                z=beta*p%Q
                assert a%Q==(u*v+z*W[v])%Q
    print("bilinear decompositions",4*sum(4**j for j in range(1,7)),flush=True)
if __name__=="__main__":
    audit()
    transfer()
