"""Numerical checks of the exact block identities, with integer checks of the reduction."""
from fractions import Fraction
from math import pi, gcd, sqrt, isqrt
from cmath import exp
from collections import defaultdict
from random import Random

def W(x):
    return sum((x&(1<<i))*i for i in range(x.bit_length()))

def e(x):
    return exp(2j*pi*(x%1))

def phi(s,j,theta,lam):
    groups=defaultdict(lambda:[0j,0j])
    for x in range(1<<j):
        groups[(s*x-W(x))%(1<<j)][x%2]+=e(theta*x-lam*W(x)/(1<<j))
    return sum(a*b.conjugate()+b*a.conjugate() for a,b in groups.values())/(1<<j)

def T(j,x,y):
    return sum(e(x*i-y*W(i)) for i in range(1<<j))/(1<<j)

def blocks():
    rng=Random(20261226)
    checked=parts=0
    worst=0
    for j in range(2,13):
        for b in range(1,j):
            m=j-b
            for _ in range(6):
                s=2*rng.randint(1,1<<(j+3))
                theta=rng.randrange(1<<j)/(1<<j)
                lam=rng.randrange(256)/256
                lhs=phi(s,j,theta,lam)
                rhs=0j
                for a in range(1<<b):
                    u=theta+s*a/(1<<j)
                    v=(lam+a)/(1<<b)
                    rhs+=phi(s,m,u,v)*abs(T(b,(1<<m)*u-m*v,v))**2
                worst=max(worst,abs(rhs-lhs))
                checked+=1
    for b in range(1,5):
        for u in range(1,13//b+1):
            for _ in range(16):
                a=rng.randrange(2,7)
                s=rng.randrange(1,1000)
                k=a+b*u
                lam=rng.randrange(64)/64
                v=lam
                prod=1
                q=0
                for i in range(u):
                    xi=rng.randrange(1<<b)
                    q+=xi<<(b*i)
                    v=(v+xi)/(1<<b)
                    prod*=T(b,(s-(k-(i+1)*b))*v,v)
                assert (q+lam)/(1<<(k-a))==v
                worst=max(worst,abs(prod-T(k-a,(s-a)*v,v)))
                parts+=1
    assert worst<1e-8
    print("split_phi",checked,"telescoping_product",parts,"largest_abs_error",worst)


def reduction():
    rng=Random(123411)
    small=large=hits=0
    for B in [16,32,64,128,256,512]:
        for N in [15,49,101,377,523]:
            for J in [2,4,8,16,32]:
                if J>=min(B,N):continue
                for _ in range(8):
                    q=rng.randrange(B)
                    v=rng.randrange(B)
                    M=B*J
                    for l in range(1,J):
                        x=q*J+l
                        assert M//gcd(M,x)>=2*B
                        for d in range(1,N+1):
                            p=(d*x+M//2)//M
                            if abs(d*x-p*M)*N<=M:
                                g=gcd(d,p)
                                d//=g
                                p//=g
                                break
                        else:raise AssertionError
                        for y in range(1,3*N+1):
                            z,w=divmod(y*x-v*J+M//2,M)
                            w-=M//2
                            if abs(w)>2*J:continue
                            hits+=1
                            if d*d<=B:
                                left=y*(d*x-p*M)
                                assert left==M*(z*d-y*p)+d*v*J+d*w
                                assert 0<abs(left)<=3*M
                                small+=1
                            else:
                                num=y*p*B-v*d
                                r=min(num%(d*B),(-num)%(d*B))
                                assert r<=2*d+3*B
                                large+=1
    print("integer_hits",hits,"small_denominator",small,"large_denominator",large)


if __name__=='__main__':
    blocks()
    reduction()
