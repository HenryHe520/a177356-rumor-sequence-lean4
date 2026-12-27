"""Check the split into two blocks.  All modular steps are integer equalities."""
from random import Random
from collections import Counter
from math import cos,pi
import numpy as np


def weight(z):
    return sum(((z>>i)&1)*i*(1<<i) for i in range(z.bit_length()))


def root(x,a,r,D):
    return (weight(x)-r)*pow(x+a,-1,D)%D


def check_algebra():
    rng=Random(17735693)
    for _ in range(12000):
        g=rng.randrange(1,15)
        k=rng.randrange(g,3*g+1)
        d=k+g+rng.randrange(g+1)
        h=2*d+rng.randrange(2)
        a,r=rng.randint(-200,200),rng.randint(-200,200)
        y=2*rng.randrange(1<<(k-1))+((1-a)%2)
        q=1<<g
        D=1<<h
        u,v=rng.randrange(q),rng.randrange(q)
        xi=rng.randrange(1,D,2)
        Y=y+(v<<k)
        # Highest free word
        t=rng.randrange(1<<d)
        M=root(Y,a,r,D)
        inv=pow(Y+a,-1,D)
        assert root(Y+(t<<(h-d)),a,r,D)==(M+(inv*(weight(t)+(h-d-M)*t)<<(h-d)))%D
        # Movement of phase in a block
        p=root(y,a,r,D)
        b=xi*pow(y+a,-2,D)%q
        c=(h-g-2*p)*b%q
        lhs=0
        for j in range(1,g+1):
            i=k+j
            dy=xi*((M-h+i)*inv-(p-h+i)*pow(y+a,-1,D))%D
            assert dy%(1<<k)==0
            assert ((dy>>k)-b*(weight(v)+(h-j-2*p)*v))%(1<<j)==0
            lhs+=((u>>(g-j))&1)*(dy>>k)*(1<<(g-j))
        rhs=(b*(weight(u)*v+u*weight(v))+c*u*v)
        assert (lhs-rhs)%q==0
    print('block and high-word congruences',12000,flush=True)


def check_trace():
    for g in range(1,6):
        q=1<<g
        x=np.arange(q)
        w=np.array([weight(int(a)) for a in x])
        main=x[:,None]*x
        extra=x[:,None]*w+w[:,None]*x
        phases=np.exp(2j*pi*x/q)
        count=sum((i*j)%q==0 for i in range(q) for j in range(q))*q*q
        assert 2*count==(g+2)*q**3
        actual=[]
        for beta in range(1,q,2):
            agg=0.0
            for c in range(q):
                A=phases[(beta*extra+c*main)%q]/q
                H=A@A.conj().T
                s=float(np.sum(np.abs(H)**2))
                assert float(np.linalg.norm(A,2))**4<=s+1e-10
                agg+=s
            actual.append(agg/q)
        assert max(actual)<=count/q**4+1e-10
        print('g',g,'worst average trace',round(max(actual),10),'upper',count/q**4,flush=True)


def check_lifts():
    cases=0
    for h in range(2,11):
        q=1<<h
        w=list(map(weight,range(q)))
        for a,r in [(0,0),(0,1),(1,-2),(2,-31),(-3,13)]:
            for b in range(1,h):
                l=h-b
                p=1<<l
                for s in range(min(q,72)):
                    real=Counter(x%p for x in range(q) if (x+a)%2 and ((x+a)*s-w[x]+r)%q==0)
                    compact=Counter((s-l)*x-w[x] for x in range(1<<b))
                    hi=Counter()
                    for t,c in compact.items():
                        hi[t%(1<<b)]+=c
                    lifted=Counter()
                    for x in range(p):
                        if not (x+a)%2:continue
                        z=root(x,a,r,q)
                        if (z-s)%p:continue
                        i=((x+a)*((z-s)//p))%(1<<b)
                        assert (((x+a)*s+r-w[x])//p+i)%(1<<b)==0
                        if hi[i]:
                            lifted[x]=hi[i]
                    assert lifted==real
                    cases+=1
    print('direct odd-coefficient extensions',cases,flush=True)


if __name__=='__main__':
    check_algebra()
    check_trace()
    check_lifts()
    print('OK')
