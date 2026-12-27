"""Verify the binary/quaternary rational-line recovery without floating point."""
from math import gcd
from fractions import Fraction as F
from random import Random
from functools import cache

@cache
def rhoC(p,q):
    x=p
    seen={}
    u=v=F(0)
    a=b=F(1)
    while x not in seen:
        seen[x]=(u,v,a,b)
        u+=a*F(x,q)
        v+=b*F(x*(q-x),q*q)
        x=2*x%q
        a/=2;b/=4
    u0,v0,a0,b0=seen[x]
    return u0+(u-u0)/(1-a/a0),2*F(p,q)-v0-(v-v0)/(1-b/b0)

def orbit(m,z,D):
    U=Z=0
    for j in range(1,D+1):
        b=int(2*z>m+j)
        Z=4*Z+b*(4*z-m-j-2)
        z=2*z-b*(m+j)
        assert 1<=z<=m+j+1
        U=2*U+b
    return U,Z

def main():
    rng=Random(298)
    n=24
    N=1<<n
    ell=n//2
    D=110
    X=1<<D
    tot=even=separate=zero=0
    for _ in range(2400):
        q=rng.randrange(3,90,2)
        r=(q-1).bit_length()
        k=rng.randrange(ell-r+1)
        Q=q<<k
        p=rng.randrange(1,Q)
        if gcd(p,Q)>1:continue
        y=F(p,Q)
        rho,C=rhoC(p,Q)
        H=round(Q*rho)
        m=rng.randrange(N,2*N-Q)
        m+=(-H*pow(p,-1,Q)-m)%Q
        z=(H+p*m)//Q
        V=2*p*Q*z-p*p*m
        U,Z=orbit(m,z,D)
        assert max(abs(Q*b-p*X) for b in (U,U+1))*N<=X
        assert (Z>>(2*(D-k-r-ell)))==((Z+4*(m+D+3))>>(2*(D-k-r-ell)))
        s=F(Z,X*X)
        residual=s+C-F(V,Q*Q)
        assert abs(residual)+F(4*(m+D+3),X*X)<F(4,N*Q*Q)
        assert U>>(D-k)==(p//q)
        # The first k binary digits and the shifted rational numerator.
        for u in {k,n+k-r,rng.randint(k,n+k-r)}:
            nums=p*pow(2,u-k,q)%q
            assert (p//q)*q+nums*pow(2,k-u,q)%q==p
            block=(U>>(D-u-2*r))%(4**r)
            dist=(F(block,4**r)-F(nums,q))%1
            assert min(dist,1-dist)<=F(4,4**r)
        # Read two separated blocks of the fractional part of the extremum.
        for v in {k,k+r,k+ell,rng.randint(k,k+ell)}:
            d=(s*4**v)%1
            addr=(d*4**r)//1
            mid=(F(addr,4**r)+C*4**v)*q*q
            a=(4**(v-k)*V)%(q*q)
            assert min(abs((j-a+q*q//2)%(q*q)-q*q//2) for j in [mid//1,mid//1+1])<=5
            vk=a*pow(4,k-v,q*q)%(q*q)
            high=(((s%1)*4**k)//1+C*4**k-F(vk,q*q))
            b=((V-vk)//(q*q))%4**k
            assert b in {(high//1+h)%4**k for h in range(-2,4)}
            w=vk+b*q*q
            assert w==V%(Q*Q)
            assert (w-2*p*H)*pow(p,-2,Q*Q)%(Q*Q)==m%(Q*Q)
            separate+=1
        tot+=1
        even+=(k>0)
        zero+=(k==0)
    print('directions',tot,'even denominators',even,'odd denominators',zero)
    print('shifted recovery checks',separate)
if __name__=='__main__':
    assert __debug__
    main()
