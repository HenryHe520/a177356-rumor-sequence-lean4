"""Exact integer checks of history formulas and numerical Fourier checks."""
from random import Random
from math import cos,sin,pi,log2
from collections import Counter
import numpy as np
rng=Random(177356)
def W(x):
    return sum((j<<j) for j in range(x.bit_length()) if (x>>j)&1)

def constants():
    k=log2(32/15)/2
    C=(cos(pi/8)**1.5+sin(pi/8)**1.5)/2
    w0=(.75-log2(C)+1+k)/18
    w1=(1-log2(cos(pi/16)))/4
    assert w0-1/6>.007
    assert (1-w0)*1.21<1 and (1-w1)*1.345<1
    print("k C w0 w1 limits",k,C,w0,w1,1/(1-w0),1/(1-w1))

def S(x,A,r,q):
    return ((W(x)-r)*pow(x+A,-1,q))%q

def value(y,i,l,xi,A,r):
    q=1<<i
    b=(xi*pow(y+A,-1,q)*(S(y,A,r,q)-l+i))%q
    return abs(cos(pi*b/q))

def parity():
    count=0
    for l in range(2,15):
        q=1<<l
        for A in (-5,0,4,33):
            for r in (l%2,84-l,3*l):
                for x in range(1-A%2,q//2,2):
                    assert (S(x+q//2,A,r,q)-S(x,A,r,q))%q==q//2
                    count+=1
    print("top flips",count)
    bound=cos(pi/16)**2/4
    best=0
    for _ in range(1500):
        i=rng.randrange(5,22)
        l=rng.randrange(i,i+10)*2
        a=rng.randrange(-80,100)
        r=rng.randrange(1,100,2)
        y=2*rng.randrange(1<<(i-5))+1-a%2
        xi=rng.randrange(1,10001,2)
        z=0
        for j in range(16):
            p=y+(j<<(i-4))
            b=1
            for t in range(i-3,i+1):
                b*=value(p,t,l,xi,a,r)
            z+=b/16
        best=max(best,z)
        assert z<=bound+1.e-10
    print("four-factor max sample",best,"bound",bound)

def triple():
    count=0
    for l in (7,13,19):
        g=l//6
        q=1<<g
        for A,r in ((0,0),(3,8),(-7,-44)):
            tab=np.array([W(i) for i in range(q)])
            grid=np.arange(q)
            K=grid[:,None]*grid[None,:]
            F=tab[:,None]*grid[None,:]+grid[:,None]*tab[None,:]
            for xi in range(1,32,2):
                for y0 in range(1-A%2,q,2):
                    beta=xi*pow(y0+A,-2,q)%q
                    D=beta*(l-g-2*S(y0,A,r,q))%q
                    U=np.exp(2j*pi*((beta*F+D*K)%q)/q)/q
                    bound=np.linalg.norm(U,ord=2)
                    for k in (g,2*g):
                        ybase=y0+(rng.randrange(1<<(k-g))<<g)
                        av=0
                        for v in range(q):
                            y=ybase+(v<<k)
                            b=1
                            for i in range(k+1,k+g+1):
                                b*=value(y,i,l,xi,A,r)
                            av+=b/q
                        assert av<=bound+1.e-10
                        count+=1
    print("matrix blocks",count)

def actual(n,r,h):
    N=1<<n
    q=1<<h
    R=Counter(S(x,0,r,q) for x in range(1,q,2))
    a=b=0
    for m in range(N,2*N):
        y=np.arange(1,m-h+1)
        for i in range(m-h+1,m):
            y=(2*y)%i
        val=int(np.count_nonzero(2*y==m+r))
        assert val<=R[m%q]
        a+=val
        b+=R[m%q]
    print("n r h actual formal expected",n,r,h,a,b,N//2)
if __name__=="__main__":
    constants()
    parity()
    triple()
    for n in (7,8,9,10):
        for r in (0,1):
            actual(n,r,int(n*(1.21 if r==0 else 1.345)))
