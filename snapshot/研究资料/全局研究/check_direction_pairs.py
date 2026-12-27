"""Exact rational tests of the two-frequency inverse, grid and angular derivative."""
from fractions import Fraction as F
from random import Random
from collections import Counter
from itertools import combinations
import numpy as np

def vector(t,h,x):
    return x,x*t,x*t*t,-x*h,-x*h*t

def inverse(t,a):
    A,B,C,V,W=a
    V,W=-V,-W
    s=(C-t*B)/(B-t*A)
    y=(B-t*A)/(s-t)
    x=A-y
    h=(s*V-W)/(x*(s-t))
    k=(W-t*V)/(y*(s-t))
    return s,x,y,h,k

def check_inverse():
    rng=Random(72)
    exact=cancel=0
    for j in range(6000):
        t,s,h,k,x,y=(F(rng.randrange(-120,121),rng.randrange(1,61)) for i in range(6))
        if j%3==0: y=-x
        if t==s or x*y==0: continue
        p=tuple(u+v for u,v in zip(vector(t,h,x),vector(s,k,y)))
        assert inverse(t,p)==(s,x,y,h,k)
        exact+=1
        cancel+=int(p[0]==0)
    print("exact inversions",exact,"zero first component",cancel)
    values=[(t,h,j) for t in range(9) for h in range(1,8) for j in range(-6,7) if abs(j)>=3]
    pairs=0
    counts=Counter()
    for (t,h,x),(s,k,y) in combinations(values,2):
        if t==s: continue
        p=tuple(u+v for u,v in zip(vector(t,h,x),vector(s,k,y)))
        counts[p]+=1
        pairs+=1
    assert max(counts.values())<=9
    print("integer pairs, sums, max decompositions",pairs,len(counts),max(counts.values()))

def check_derivative():
    rng=np.random.default_rng(2)
    z=rng.uniform(-2,2,(20000,5))
    t=rng.uniform(-2,2,len(z))
    u=rng.uniform(0.5,6,len(z))
    y=-t*u
    A,B,C,v1,v2=z.T
    deriv=A+B*t+C*t*t-(v1+t*v2)/u
    for m in [12,16,20]:
        r=2.**(-m)
        # exp rH with traceless H; normalized truncation is exact SL2.
        fact=np.sqrt(1+r*r*(A*C-B*B/4))
        yy=(y+r*(y*B/2-u*A))/fact+r*v1
        uu=(u+r*(y*C-u*B/2))/fact+r*v2
        worst=np.max(abs(-yy/uu-t-r*deriv))/(r*r)
        print("step",m,"max error/r^2",round(float(worst),6))
        assert worst<200
    for n in [100,1000]:
        for k in range(4*n,10*n+1):
            K=k/(10*n)
            S=0.44*K
            assert 2*max(0,0.56*K-0.5+1e-5)<0.35*S
            assert -3+.004+26*.005<-2.8
            assert 8e-5-.44*S<-.07

if __name__=="__main__":
    check_inverse()
    check_derivative()
