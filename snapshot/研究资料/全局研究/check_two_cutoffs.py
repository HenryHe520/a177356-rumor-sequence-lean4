"""Integer checks of the low bits, exact cutoff, and two differences."""
from collections import Counter
from itertools import product
from random import Random
from check_frequency_halving import exact
from math import cos,pi,fsum

def starts(t,xi,H):
    def centered(i):
        s=1<<i
        v=(t+i)*xi%s
        return v-s if 2*v>=s else v
    u=[centered(i) for i in range(H+1)]
    assert u[1]==0
    e=[(u[i+2]-2*u[i+1]+u[i])>>i for i in range(H-1)]
    assert max(map(abs,e))<=4 and e[0]&1
    A=B=0
    for i,v in enumerate(e):
        A-=(i+1)*(v<<i)
        B+=v<<i
        assert A+(i+1)*B==u[i+1]
        assert (B-xi)%(2<<i)==(A-t*xi)%(2<<i)==0
    return e

def audit(t,m,e,s,J):
    A=-sum((i+1)*(x<<i) for i,x in enumerate(e[:J]))
    B=sum(x<<i for i,x in enumerate(e[:J]))
    W=sum(i*(x<<i) for i,x in enumerate(s[:J]))
    X=sum(x<<i for i,x in enumerate(s[:J]))
    h=m-t
    val=h*X*B-W*B+A*X
    assert B*X%2 and val%(1<<J)==0
    if abs(val)<1<<J:
        assert h*B*X==W*B-A*X
    return val

def trials():
    rng=Random(42)
    n=0
    for _ in range(5000):
        H=rng.randrange(10,65)
        b=H//2
        s=[rng.choice([-1,1])]+[rng.randrange(-1,2) for _ in range(b-1)]
        X=sum(x<<i for i,x in enumerate(s))
        W=sum(i*(x<<i) for i,x in enumerate(s))
        h=rng.randrange(H,2*H+1)|1
        m=(1<<H)+(1<<(H-1))+W*pow(X,-1,1<<b)%(1<<b)
        t=m-h
        xi=rng.getrandbits(H)|1
        e=starts(t,xi,H)
        for J in range(1,b+1):
            audit(t,m,e,s,J)
            n+=1
    print("random congruences",n)
    for q in range(5,128):
        H=4*q+16
        b=H//2
        t=(3<<(H-1))-1
        h=(2<<q)-1
        m=t+h
        s=[-1]*q+[1]+[0]*(b-q-1)
        e=starts(t,1,H)
        assert e[:b]==[1]+[0]*(b-1)
        assert H+1<=h<=1<<H
        J=q+(128*h-1).bit_length()
        assert J<=b and audit(t,m,e,s,J)==0
    print("exact sparse cutoffs",123)

def differences():
    signs=Counter()
    for t in range(8,65):
        for h in range(2,11):
            L=exact(t,h)
            a=exact(t+1,h-1)
            b=exact(t,h-1)
            c=exact(t+1,h-2)
            v,v0=L-a,b-c
            g,g0=L-b,a-c
            delta=v-v0
            assert min(v,v0,g,g0)>=0
            assert delta==g-g0 and abs(delta)<=min(max(v,v0),max(g,g0))
            assert abs(v-fsum(prod_w(t,h,xi) for xi in range(1,1<<h,2)))<1e-8
            signs[(delta>0)-(delta<0)]+=1
    print("double difference signs",sorted(signs.items()))

def prod_w(t,h,xi):
    v=1.
    for i in range(1,h+1):
        v*=cos(pi*(((t+i)*xi%(1<<i))/(1<<i)))**2
    return v

if __name__=="__main__":
    trials()
    differences()
