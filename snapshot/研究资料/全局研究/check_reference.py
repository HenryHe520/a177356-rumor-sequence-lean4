"""Exact checks of denominator growth and block separation for q m=P*2^k+d."""
from fractions import Fraction as F


def val(n,p):
    assert n>0
    count=0
    while n%p==0:
        count+=1
        n//=p
    return count


def rho(x):
    if not x:
        return F(0),1
    a,D=x.numerator,x.denominator
    assert D%2
    b=a
    w=0
    for h in range(1,500001):
        c,b=divmod(2*b,D)
        w=(w<<1)+h*c
        if a==b:
            return (w+h*x)/((1<<h)-1),h
    raise ValueError('check period budget exceeded')


def audit(P,q,k,d,y,t,prime,alpha=F(0)):
    B=1<<k
    m,r=divmod(P*B+d,q)
    assert r==0 and m*2*q>=B
    if alpha:
        z=m*alpha.numerator//alpha.denominator + y
        R=2*q*(abs(y)+4)
    else:
        z=y
        R=1+2*q*y
    assert 1<=z<=m and 2*R*alpha.denominator<B
    v,w=2%prime,1
    while v!=1:
        v,w=2*v%prime,w+1
    jump=val((1<<w)-1,prime)+val(P,prime)
    count=0
    print('P q k d offset t prime',P,q,k,d,y,t,prime,'seed ratio',alpha)
    print('block prev-period bits(new D) v(new D) bits(new R) min-distance bits beyond forced steps')
    for i in range(t):
        D=alpha.denominator
        r,h=rho(alpha)
        if alpha:
            assert val(D,prime)>val(h,prime)
        a2=((q*z-(d+i*q*k)*alpha-q*r)/P)%1
        D2=a2.denominator
        assert D2>1 and D2%2==1
        if alpha:
            assert val(D2,prime)==val(D,prime)+jump
        R2=R*(1+abs(d)+q*(i+1)*k+8*q*D)
        assert 2*D2*R2<B, (i,k,D2.bit_length(),R2.bit_length())
        smallest=None
        start=z
        for j in range(k):
            if not alpha and 2*(R<<j)<B:
                assert z==start<<j
            else:
                dist=min(z,m+2-z)
                assert 4*D*D2*R*dist>=m
                if smallest is None or dist<smallest:
                    smallest=dist
            m+=1
            z=(2*z)%m
            count+=1
        assert 2*D2*min(z,m+2-z)>=m
        # z=m*x+rho(x), with 0<=rho<=2.
        assert abs(D2*z-m*a2.numerator)*B <= D2*(R2*m+2*B)
        print(i+1,h,D2.bit_length(),val(D2,prime),R2.bit_length(),smallest.bit_length())
        alpha,R=a2,R2
    return count


if __name__=='__main__':
    n=0
    for d in (-78,0,9):
        n+=audit(3,1,512,d,1,4,3)
    n+=audit(3,1,16384,0,1,5,3)
    n+=audit(3,5,512,2,2,4,3)
    n+=audit(1,1,512,-2,1,3,3,F(1,3))
    n+=audit(9,4,512,0,3,3,3)
    n+=audit(5,1,512,-513,2,3,5)
    print('actual steps verified',n)
