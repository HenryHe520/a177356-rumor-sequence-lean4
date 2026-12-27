"""Exact checks for rational shadows and long runs. No floating-point tests."""
from fractions import Fraction
from math import gcd, lcm
from random import Random
from functools import cache

@cache
def order(b):
    assert b % 2
    d=1
    while (1<<d)%b!=1%b:
        d+=1
    return d

@cache
def primes(n):
    ans=[]
    f=3
    assert n%2
    while f*f<=n:
        if n%f==0:
            ans.append(f)
            while n%f==0: n//=f
        f+=2
    if n!=1: ans.append(n)
    return ans

def valuation(x,r):
    assert x
    v=0
    while x%r==0:
        x//=r
        v+=1
    return v

def rho(a,b):
    # Directly sum shifted tails of the periodic expansion.
    d=order(b)
    num=0
    for _ in range(d):
        num=2*num+a
        a=(2*a)%b
    return Fraction(2*num,b*((1<<d)-1))

def check_shadows():
    rng=Random(177356)
    total=0
    lift=0
    full=0
    max_v=0
    for _ in range(7000):
        b=rng.randrange(3,122,2)
        a=rng.randrange(1,b)
        if gcd(a,b)!=1: continue
        p=rng.randrange(1,34,2)
        x=Fraction(a,b)
        d=order(b)
        r=primes(b)[-1]
        f=rng.randrange(-500,501)
        y=(-f*x-rho(a,b))%1
        T=(1<<d)-1
        L=lcm(d,order(p))
        A=p*L
        for j in {0,p-1,rng.randrange(p)}:
            z=(y+j)/p
            c=z.denominator
            assert c>1 and p*b*T%c==0 and (p*T*z+d*x).denominator==1
            assert valuation(c,r)==valuation(T,r)+valuation(p,r)+valuation(b,r)-valuation(d,r)
            assert valuation(c,r)>valuation(T,r)
            S=pow(2,A,c)-1
            assert S*S%c==0
            # For the AP argument check the congruence directly.
            t=rng.randrange(1,3000)
            assert pow(2,A*t,c)==(1+t*S)%c
            v=c//gcd(pow(2,L,c)-1,c)
            assert pow(2,L*v,c)==1
            max_v=max(max_v,v)
            if v<=20:
                assert len({pow(2,L*h,c) for h in range(v)})==v
                full+=1
            new=[s for s in primes(p) if c%s==0 and T%s!=0]
            l=lcm(d,*(s-1 for s in new))
            v2=c//gcd(pow(2,l,c)-1,c)
            if v2%r:
                assert any((s-1)%r==0 and s>=2*r+1 for s in new)
                lift+=1
            if v2<=30:
                actual={pow(2,l*h,c) for h in range(v2)}
                grid={(1+h*(c//v2))%c for h in range(v2)}
                assert actual==grid
            total+=1
    print('transitions, with v<=20, using larger-prime case, max v',total,full,lift,max_v)

def step_bound(D,j,k):
    s=(D&-D).bit_length()-1
    return sum(((j+1)*k-i)*(1<<i) for i in range(D.bit_length()) if D>>i&1)+(2<<s)

def check_runs():
    # Small size alone is not a hypothesis of the theorem.
    # Test a counterexample to that shortcut as well as divisible starts.
    total=0
    links=0
    varies=0
    for k in [128,192,256,384,512,768,1024]:
        H=k//8
        for p in [1,3,5,9,33]:
            M=p<<k
            for r in (b*p<<(k//3) for b in (1,3,5,7,12,41,512)):
                for u in (0,1):
                    z=M+2-r if u else r
                    prev=r
                    for i in range(1,6*k+H+1):
                        t=M+i
                        flag=2*z>t
                        z=2*z-t*flag
                        assert 1<=z<=t+1
                        j=(i+k//2)//k
                        if p==1 and abs(j*k-i)<=H:
                            assert flag==((j+u)%2),(k,r,u,i,j)
                            total+=1
                        if i%k==0:
                            d=min(z,t+2-z)
                            if prev%(p<<H):break
                            assert d==step_bound(prev//p,j-1,k),(p,k,r,u,i,d)
                            assert d%((prev&-prev))==0
                            links+=1
                            varies+=p>1
                            prev=d
    print('bits around centers (p=1, test family only)',total)
    print('exact links and subset with p>1',links,varies)
    k=128
    z=2
    bits=[]
    for i in range(1,k+17):
        x,z=divmod(z*2,(1<<k)+i)
        bits.append(x)
    assert bits[k-2:k+3]==[0,1,1,1,1]
    print('small start without divisibility k=128 r=2', ''.join(map(str,bits[k-16:k+16])))

if __name__=='__main__':
    check_shadows()
    check_runs()
