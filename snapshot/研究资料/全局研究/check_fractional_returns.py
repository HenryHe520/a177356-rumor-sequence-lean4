"""Finite packing/cover, renewal kernel and exact bounds for the constants."""
from fractions import Fraction as F
from math import factorial
from itertools import product
from collections import defaultdict
from decimal import Decimal, localcontext

def greedy(p,a,d):
    # capacity d, one site per grid point, windows of a points
    total=[0]
    for i,v in enumerate(p):
        total.append(min(total[-1]+v,total[max(0,i+1-a)]+d))
    return total

def cover(p,a,d):
    n=len(p)
    t=[0]*(n+a+1)
    for i in range(n-1,-1,-1):
        t[i]=min(p[i]+t[i+1],d+t[i+a])
    return t[0]

def audit():
    d=3
    count=0
    for p in product(range(d+1),repeat=7):
        for a in range(1,9):
            x=greedy(p,a,d)
            assert x[-1]==cover(p,a,d)
            for u in range(d):
                positions=[i for i in range(len(p)) if (u-x[i])%d<x[i+1]-x[i]]
                assert all(j-i>=a for i,j in zip(positions,positions[1:]))
            count+=1
    print("packing cover and integral selections",count)

def lattice():
    count=0
    for d in range(1,6):
        for L in range(1,6):
            for q,p in ((F(1,2),F(1,3)),(F(2,3),F(4,5))):
                masses={}
                for word in product(range(d+1),repeat=L):
                    s=sum(word)
                    if s>d:continue
                    j=L-word.count(0)
                    masses[word]=(p/(1-p))**j*(1-q)**(j-(s==d))*q**(s-j)
                out=defaultdict(F)
                for word,z in masses.items():
                    w=word[1:]
                    u=d-sum(w)
                    if u==0:
                        out[w+(0,)]+=z
                        continue
                    out[w+(0,)]+=z*(1-p)
                    for r in range(1,u+1):
                        out[w+(r,)]+=z*p*q**(r-1)*(1 if r==u else 1-q)
                assert out==masses
                count+=len(masses)
    print("states in discrete invariant-law tests",count)

def rate(lam,a,c,K=64):
    # Remove the common factor exp(-c). On j active sites draw Exp(c) marks.
    z=m=F(0)
    t=a*lam
    for k in range(K+1):
        for j in range(k+2):
            mass=F(c**k,factorial(k))*F(t**j,factorial(j))
            z+=mass
            m+=mass*((F(j,c) if k>j else F(0))+(k==j-1))
    assert z>=m>0
    # For each k the factor j/c can exceed 1, so bound the numerator's
    # tail separately by the sum over j>=1 of (j/c)t^j/j! plus exp(t).
    dz=3**t*F(c**(K+1),factorial(K+1))/(1-c/(K+2))
    dm=dz*(1+t/c)
    lo=m/(a*(z+dz))
    hi=(m+dm)/(a*z)
    assert hi-lo<F(1,10**50)
    return lo,hi

def decimal(x):
    with localcontext() as ctx:
        ctx.prec=25
        return str(Decimal(x.numerator)/Decimal(x.denominator))

if __name__=="__main__":
    audit()
    lattice()
    bounds={1:164043,2:180415,3:186591,5:191810,7:194119,9:195418}
    for lam,up in bounds.items():
        low,high=rate(lam,5,F(43,200))
        assert F(up-1,10**6)<low<high<F(up,10**6)
        print("intensity",lam,"rate rounded",decimal(low),"upper",up,"/10^6")
