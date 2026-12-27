"""Checks of signed cutoffs, disjoint intervals and finite-state coding."""
from check_exit_cost import rho
from functools import cache
rho=cache(rho)
from random import Random
from math import gcd
from fractions import Fraction as F
from itertools import product
from collections import Counter

def steps(d,z,sig,L):
    X=V=0
    for i in range(1,L+1):
        a=d+sig*i
        b=int(2*z>a)
        z=2*z-a*b
        if not (0<z<=a+(1 if sig==1 else -3)):return None
        X=2*X+b
        V=2*V+i*b
    return X,V,z

def cases():
    r=Random(2961)
    N=1<<43
    u=36
    L=72
    for sig in (1,-1):
        ct=dy=holes=0
        for _ in range(5000):
            q=(1<<r.randrange(12)) if r.randrange(4)==0 else r.randrange(3,160)
            p=r.randrange(q+1)
            if gcd(p,q)!=1:continue
            y=F(p,q)
            off=sig*rho(p%q,q)
            a=round(q*off)+r.choice([-1,1])*r.randrange(1,25)
            d=r.randrange(N,2*N)
            d+=(-a*pow(p,-1,q)-d)%q
            z=(a+d*p)//q
            if not (0<z<=d+(1 if sig==1 else -3)):continue
            trial=steps(d,z,sig,L)
            if trial is None:
                holes+=1
                continue
            X,V,last=trial
            assert (z<<L)==d*X+sig*V+last
            x=F(X,1<<L)
            dyadic=(q&(q-1)==0)
            left=dyadic and x<y
            assert X>>(L-u)==(p<<u)//q-left
            v=rho(p%q,q)+(F(2,q) if left else 0)
            D=q*z-p*d-sig*q*v
            if dyadic:
                assert D.denominator==1 and D
                dy+=1
            G=D-sig*q*(F(V,1<<L)-v)+sig*q*L*(x-y)
            assert (y+G/(q*(d+sig*L))-x)*(1<<L)==F(last,d+sig*L)
            assert abs(D-(q*x-p)*(d+sig*u))<=q*(F(2,1<<u)+F(last,1<<L))
            if not dyadic:
                f,g=p,q
                val=z
                for j in range(14):
                    h=d+sig*(j+1)
                    b=(X>>(L-j-1))&1
                    assert b==2*f//g
                    f=2*f-b*g
                    if g%2==0:f//=2;g//=2
                    else:D*=2
                    val=2*val-h*b
                    assert g*val-h*f-sig*g*rho(f,g)==D
            ct+=1
        print("direction",sig,"cutoffs, dyadics, stopped",ct,dy,holes)

def disjoint():
    r=Random(2962)
    ct=0
    for _ in range(1800):
        pairs=[(s,r.randrange(s+1,min(512,s+61)+1)) for s in r.sample(range(512),80)]
        chosen=[]
        for i,j in sorted(pairs,key=lambda p:p[0]-p[1]):
            bad=[(a,b) for a,b in chosen if a<j and i<b]
            if not bad:
                chosen.append((i,j))
                continue
            a,b=bad[0]
            assert 2*a-b<=i<j<=2*b-a
            ct+=1
        assert 3*sum(b-a for a,b in chosen)>=len(pairs)
    print("disjoint selections, covered intervals",1800,ct)

@cache
def weight(t):
    w=F(1)
    for a,b in (t[:2],t[2:]):
        if a+b:w*=F(a**a*b**b,(a+b)**(a+b))
    return w

def machine():
    length=8
    m=4
    hist=tests=0
    for table in product((0,1),repeat=4):
        for side,start in product((0,1),repeat=2):
            groups=Counter()
            for word in product((0,1),repeat=length):
                state=start
                path=[]
                for x in (word if side==0 else word[::-1]):
                    i=2*state+x
                    path.append(i)
                    state=table[i]
                if side:path.reverse()
                def typ(seq):return tuple(seq.count(k) for k in range(4))
                t=typ(path)
                groups[t]+=1
                factor=F(1)
                for i in range(length-m+1):
                    factor*=weight(typ(path[i:i+m]))
                assert factor>=weight(t)**m
                tests+=1
            for t,c in groups.items():
                assert c*weight(t)<=1
                hist+=1
    print("binary machines incl. direction and initial state",64,
          "words tested",tests,"type groups",hist)

if __name__=='__main__':
    assert __debug__
    cases()
    disjoint()
    machine()
