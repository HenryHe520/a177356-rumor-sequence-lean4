"""Exact checks of rational slopes, carries and histories. Python 3.10+."""
from fractions import Fraction
from math import gcd
from collections import Counter
from check_grouped_law import F, W


def period(a,q):
    d=1
    while (1<<d)%q!=1:
        d+=1
    B=1<<d
    X=(B-1)*a//q
    rho=sum(Fraction(i*int(v),1<<i) for i,v in enumerate(f'{X:0{d}b}',1))
    rho=rho*Fraction(B,B-1)+Fraction(d*a,q*(B-1))
    assert rho==Fraction(W(X),1-B)+Fraction(d*B*X,(B-1)**2)
    return d,rho


def low(r,k):
    m=1<<k
    return r.numerator*pow(r.denominator,-1,m)%m


def val(r):
    assert r and r.denominator%2==1
    return (r.numerator&-r.numerator).bit_length()-1


def phases(a,q):
    d,_=period(a,q)
    P=4*d//gcd(d,4)
    M=P&-P
    A=low(Fraction(-a,q),P+M.bit_length())
    rr=[(A>>i)%M for i in range(P)]
    out=[]
    for s in range(M):
        cnt=sum((F(s-i,x)-F(s-i,r))%M==0
                for i,r in enumerate(rr) for x in range(1-r%2,M,2))
        out.append(Fraction(4*cnt,P))
    assert sum(out)==2*M and min(out)>0
    if M==4:
        assert set(out)=={2}
    return out


def hist(a,q,I,H):
    Q=1<<H
    _,rho=period(a,q)
    A=Fraction(-a,q)
    r=Fraction(I,q)-rho
    w=val(r)
    ref=low(A,H)
    assert low(rho,H)==W(ref)%Q
    for j in range(1,H+1):
        assert ((q*F(0,ref%2**j)+I)%2**j==0)==(j<=w)
    direct=Counter()
    groups=Counter()
    for x in range(Q):
        j=H if x==ref else val(x-ref)
        if j==H:
            if w>=H:
                for s in range(Q):
                    direct[s,j]+=1
                    groups[s,j]+=1
            continue
        d=q*x+a
        c=q*W(x)-I
        assert val(d)==j
        if c%2**j:
            continue
        m=Q>>j
        u=c//2**j*pow(d>>j,-1,m)%m
        for s in range(u,Q,m):
            direct[s,j]+=1
    for j in range(min(w+1,H)):
        b=ref>>j
        m=Q>>j
        t=low(r/(1<<j),H-j)
        for x in range(1-b%2,m,2):
            u=(j+(W(x)-W(b)-t)*pow(x-b,-1,m))%m
            for s in range(u,Q,m):
                groups[s,j]+=1
    assert groups==direct
    return direct


def physical(a,q,I,H):
    d,rho=period(a,q)
    ref=low(Fraction(-a,q),H)
    s0=3*q*(1<<H)+abs(I)+H
    s0+=(-I*pow(a,-1,q)-s0)%q
    groups=hist(a,q,I,H)
    tests=0
    for s in range(s0,s0+(1<<H)*q,q):
        z=(s*a+I)//q
        counts=Counter()
        for y in range(1,s-H+1):
            x=0
            for i in range(s-H+1,s+1):
                b,y=divmod(y*2,i)
                x=2*x+b
            tests+=1
            if y==z:
                j=H if x==ref else val(x-ref)
                counts[j]+=1
        assert all(counts[j]==groups[s%2**H,j] for j in range(H+1))
    return tests


if __name__=='__main__':
    n=0
    for q in range(3,68,2):
        for a in range(1,q):
            if gcd(a,q)>1:
                continue
            d,rho=period(a,q)
            assert low(rho,75)==W(low(Fraction(-a,q),75))%2**75
            phases(a,q)
            n+=1
    print("rational identities and periodic phase means",n)
    assert phases(1,51)==[1,3,3,3,3,1,1,1]
    print("phase exponents for 1/51",*[int(x) for x in phases(1,51)])
    assert val(-3*period(1,3)[1])==3 and val(3-3*period(1,3)[1])==0
    t=0
    for a,q in [(1,3),(2,3),(3,5),(2,7),(1,51),(2,17),(5,9)]:
        d,rho=period(a,q)
        for H in (3,6,9,12):
            for I in [-9,0,1,3,8]+[low(q*rho,k+1)^(1<<k) for k in range(H+1)]:
                hist(a,q,I,H)
                t+=1
    print("complete counts by matching suffix length",t)
    print("actual initial values",sum(physical(a,q,I,H)
          for a,q in [(1,3),(2,3),(2,5),(1,51)] for I in (0,3,-1)
          for H in range(2,6)))
