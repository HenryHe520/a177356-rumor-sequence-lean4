"""Exact tests for a changing distinguished prime in the rational comparison."""
from math import gcd
from check_reference import F, rho, val


def primes(n):
    result=[]
    for a in range(2,n+1):
        if n%a==0:
            result.append(a)
            while n%a==0:
                n//=a
        if n==1:
            break
    return result


def lift(p):
    a=2
    while a%p!=1:
        a*=2
    return val(a-1,p)


def test(P,q,k,d,y,t):
    B=1<<k
    m,r=divmod(P*B+d,q)
    assert not r and gcd(P,q)==1 and y%P
    z=y
    a=F(0)
    factors=primes(P)
    r=0
    R=1+2*q*y
    records=[]
    changes=0
    for i in range(t):
        D=a.denominator
        v,h=rho(a)
        if i:
            assert val(D,r)>val(h,r)
            for u in factors:
                if u>r:assert h%u!=0
        b=((q*z-(d+i*q*k)*a-q*v)/P)%1
        E=b.denominator
        assert E>1 and E%2 and P*D*((1<<h)-1)%E==0
        if i:
            assert val(E,r)==val(D,r)+lift(r)+val(P,r)
        R*=1+abs(d)+q*(i+1)*k+8*q*D
        assert 2*R*E<B
        s=max([r]+[u for u in factors if E%u==0])
        changes+=int(r!=0 and s!=r)
        records.append((E if E.bit_length()<80 else str(E.bit_length())+"b",s,val(E,s)))
        for _ in range(k):
            m+=1
            z=2*z%m
            assert z
        assert abs(E*z-m*b.numerator)*B<=E*(R*m+2*B)
        a,r=b,s
    return records,changes


if __name__=='__main__':
    count=steps=switches=0
    for P,q,y in [(21,1,7),(21,5,7),(129,1,43),(93,1,31),(273,1,91),(15,1,5),
                  (165,7,55),(63,1,21),(63,4,7)]:
        for i in range(8):
            k=256+i
            d=(-P*2**k)%q
            if i>=4:d-=2*q
            records,changes=test(P,q,k,d,y,3)
            if i<2:print((P,q,k,d,y),'(denominator, prime, exponent)',records)
            count+=1
            steps+=3*k
            switches+=changes
    print("checked",count,"cases",steps,"physical steps",switches,"prime switches")
