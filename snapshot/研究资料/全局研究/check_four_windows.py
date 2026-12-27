"""Exact arithmetic checks for the four-window split. Synthetic y, no path assumption."""
from fractions import Fraction as F
from math import gcd,floor
from random import Random
from collections import defaultdict


def frac(x):return x-floor(x)


def rho(s):
    # Finite binary inputs only, represented by the terminating word.
    a,b=s.numerator,s.denominator
    assert 0<=a<b and b&(b-1)==0
    m=b.bit_length()-1
    return F(sum((m-i)*(1<<i) for i in range(m) if (a>>i)&1),b)


def nearest(y,K):
    # A direction as in the proof; exact integer arithmetic.
    for q in range(1,K+1):
        p=round(y*q)
        if abs(y*q-p)<=F(1,K):
            assert gcd(p,q)==1
            return p,q
    raise AssertionError()


def one(n,rng):
    K=1<<n
    k=rng.randrange(K,2*K)
    i=rng.randrange(1+K//2)
    y=F(rng.randrange(1,1<<(4*n+8)),1<<(4*n+8))
    p,q=nearest(y,K)
    if q<2:return None
    v=q.bit_length()-1
    Q=1<<v
    L=1<<(v//2)
    N=Q//L
    R=1<<max(0,v//3)
    a=pow(p,-1,q)
    th=y-F(p,q)
    k0=k-k%q
    r=k-k0
    c=(k0+i)*y+rho(y)
    z=frac(-(k+i)*y-rho(y))
    w=frac(-(2*k+i)*z-rho(z))
    j=q*(z+c+r*th)
    assert j.denominator==1
    j=int(j)
    assert j%q==(-r*p)%q and (-a*j)%q==r
    def phase(j,r,c,th):
        return F(2*a*j*j-i*j,q)+(2*k0+i)*c+(2*c+(2*k0+i)*th)*r+2*th*r*r
    assert frac(phase(j,r,c,th)-rho(z))==w
    height=K*K*R
    y0=F(floor(y*height),height)
    c0=(k0+i)*y0+rho(y0)
    t0=y0-F(p,q)
    assert abs(y-y0)<=F(1,height)
    assert abs(t0)*q*q<=2
    assert abs(c-c0)*K*R<=6
    Z=floor(Q*z)
    X,Y=divmod(Z,N)
    A=q*X//L
    B=q*Y//Q
    g=j-floor(q*c0)-A-B
    assert abs(g)<=12
    J=floor(q*c0)+A+g
    b=(-a*J)%q
    d=(-a*B)%q
    e=(r-b-d)//q
    assert e in (0,-1) and r==b+d+e*q
    s=d+e*q
    m=b*R//q
    b0=F(m*q,R)
    f=phase(J,b,c0,t0)-rho(F(X,L))
    h=phase(B,s,c0,t0)-(2*k0+i)*c0+4*t0*b0*s
    approx=f+h+F(4*a*A*B,q)+F(4*a*(J-A)*B,q)
    exact=phase(j,r,c0,t0)-rho(F(X,L))
    assert exact-approx==4*t0*(b-b0)*s
    assert abs(exact-approx)*R<=8
    assert abs(w-approx-round(w-approx))*R<=64
    assert abs(rho(z)-rho(F(X,L)))*L<=v//2+2
    return (e,g,int(q>=K//4),int(th<0))


def crowd(q,a):
    v=q.bit_length()-1
    Q=1<<v
    L=1<<(v//2)
    N=Q//L
    p=pow(a,-1,q)
    buckets=defaultdict(list)
    for x in range(L):
        A=q*x//L
        s=a*A%q
        buckets[s*N//q].append((s,A))
    checked=0
    for b in buckets.values():
        b.sort()
        for (s,A),(t,B) in zip(b,b[1:]):
            r=t-s
            assert 0<r*N<q
            assert (p*r-B+A)%q==0
            c=F(L*p*r,q)
            assert abs(c-round(c))*N<=1
            checked+=1
    return checked


def main():
    alpha=F(601,1000)
    D=2*alpha-1
    d=F(1,35)
    err=(2*D+alpha-1-D*d,
         2*D+alpha-1+d*(D+alpha-1),
         2*D-1+d*D+(alpha+F(1,2)+d+d*(1+alpha))/2)
    assert max(err)<-F(1,2000)
    print("exponents",*err)
    rng=Random(120626)
    vals=[one(n,rng) for n in range(4,11) for _ in range(1000)]
    vals=[z for z in vals if z]
    print("rational phases",len(vals),"wraps",sorted(set(z[0] for z in vals)),
          "carry",min(z[1] for z in vals),max(z[1] for z in vals),
          "large q",sum(z[2] for z in vals),"negative errors",sum(z[3] for z in vals))
    total=sum(crowd(q,a) for q in range(2,256) for a in range(1,q) if gcd(a,q)==1)
    print("neighbor pairs",total)


if __name__=="__main__":
    main()
