"""Construct transition matrices from real intervals and rational orbits."""
from dyadic_ratio import go,step_edges
from fractions import Fraction
from math import gcd
from collections import Counter

def matrix(theta,w,D):
    # breakpoints represented in units 1/(2D), then sample between neighbors
    cuts=sorted({v for v in [0,D,2*D,2*theta,2*(D-w),D-2*w,3*D-2*w] if 0<=v<=2*D})
    letters=set()
    for a,b in zip(cuts,cuts[1:]):
        x=a+b
        z,C=divmod(x+4*w,4*D)
        if (x<4*theta)!=(C>=2*D):continue
        out=((2*x)%(4*D)+((8*w)%(4*D)))//(4*D)
        letters.add((z,out,int(x>=2*D)))
    A=[[0,0],[0,0]]
    for z,j,bit in letters:
        A[z][j]+=1
    return tuple(map(tuple,A))

def op(theta,w,D):
    a,v=2*theta//D,2*w//D
    s=(theta+w)//D
    sp=((2*theta)%D+(2*w)%D)//D
    if a!=v:return "UL"[v]
    return "I" if s==sp else str(sp)

def rho(a,q):
    n=a
    total=Fraction(0)
    d=0
    while True:
        total+=Fraction(n,q<<d)
        n=2*n%q
        d+=1
        if n==a:break
    return total/(1-Fraction(1,1<<d)),d

def audit():
    D=257
    tab=Counter()
    for a in range(1,D):
        for w in range(1,D):
            c=op(a,w,D)
            tab[c]+=1
            assert matrix(a,w,D)==(go((1,0),c),go((0,1),c))
    print("two-state matrices",sorted(tab.items()))
    n=0
    for r in range(3,34,2):
        ed=step_edges(r)
        for a in range(1,67):
            for b in range(1,67):
                g=(r*a+b)//67
                gp=(r*(2*a%67)+2*b%67)//67
                out=[]
                for j in range(r):
                    w=b+67*j
                    out.append(((2*w%(67*r))//67,op(r*a,w,67*r)))
                assert (gp,tuple(out)) in ed[g]
                n+=1
    print("equally spaced steps",n)
    n=0
    for q in range(3,130,2):
        for a in range(1,q):
            if gcd(a,q)>1:continue
            y,d=rho(a,q)
            r=q//gcd(q,d)
            assert y.denominator%2 and (q*y).denominator>1
            w=(y+13*Fraction(a,q))%1
            assert w.denominator>1 and w.denominator%2
            assert 2**d*w%1==(w+Fraction(d*a,q))%1
            assert pow(2,d*r,w.denominator)==1
            n+=1
    print("primitive nonzero phases",n)

if __name__=="__main__":
    audit()
