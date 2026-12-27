"""Tests of the six-letter exact starts and recovery. Uses only integer arithmetic."""
from random import Random
from collections import Counter

L = (1,-1,-2,-1,1,2)
I = (0,-2,-2,0,2,2)
A = (1,0,-1,-1,0,1)

def reference(m):
    k=m%6
    z= L[k]*m+I[k]
    assert z%3==0
    return z//3

def step(r,m):
    # positive representative in 1..m
    b,r0=divmod(2*r-1,m)
    return r0+1,b

def record(z,m,aux,q):
    # recovers s to nearest integer using first q digits plus C_{2q}
    w=m%6
    a=sum(c<<(q-j) for j,c in enumerate(z[:q],1))
    b=sum((j*c)<<(q-j) for j,c in enumerate(z[:q],1))
    c=sum(x<<(2*q-j) for j,x in enumerate(z[:2*q],1))
    d=(b<<q)+q*(c-(a<<q))
    denom=3*c-(aux*L[w]<<(2*q))
    num=(aux*I[w]<<(2*q))-3*d
    assert denom
    return (2*num+denom)//(2*denom),denom,num

def inspect(r,R,s,expect=0):
    assert 0<r<=s and 0<R<=s
    assert abs(r-R)==abs(reference(s))
    aux=1 if r-R==reference(s) else -1
    start=s
    while True:
        a,b=step(r,s+1)
        a1,b1=step(R,s+1)
        if b-b1 != aux*A[s%6]:
            assert abs(a-a1)!=abs(reference(s+1))
            break
        r,R=a,a1
        s+=1
        assert r-R==aux*reference(s)
        assert s-start<2048
    n=s.bit_length()-1
    q=n+14
    digits=[]
    future=None
    for j in range(1,2*q+1):
        m=s+j
        r,b=step(r,m)
        R,B=step(R,m)
        digits.append(b-B)
        if future is None and abs(r-R)==abs(reference(m)):
            future=j
    t,denom,num=record(digits,s,aux,q)
    assert abs(denom)*100*s >= 3*(1<<(2*q))-300*s
    assert t==s and 2*abs(s*denom-num)<abs(denom)
    t0,d0,n0=record(digits,s,aux,n)
    assert abs(t0-s)<8000
    if future is not None:
        assert future>=n-7
    assert s-start>=expect
    return s-start,abs(t0-s),future

def main():
    for m in range(1,20000):
        assert 2*reference(m)-reference(m+1)==(m+1)*A[m%6]
        assert 2*I[m%6]-2*L[m%6]==I[(m+1)%6]
    rng=Random(28975)
    for n in (10,14,18,23,31,49,80):
        total=longest=error=cases=hits=0
        earliest=10**4
        phases=Counter()
        for j in range(1200):
            m=rng.randrange(1<<n,2<<n)
            d=reference(m)
            ell=0
            if j%2==0:
                r=rng.randrange(max(1,d+1),min(m,m+d)+1)
            else:
                # assign the free letters and a binary cylinder centre well inside
                ell=n-8
                b=0
                for i in range(ell):
                    u=A[(m+i)%6]
                    b=2*b+(rng.randrange(2) if not u else int(u>0))
                r=(m*(2*b+1)+(1<<ell))>>(ell+1)
                # The second tail is shifted by the remaining periodic slope.
                # Move the first centre by half that amount.
                r += (m*L[(m+ell)%6])//(6<<ell)
            R=r-d
            if rng.randrange(2):
                r,R=R,r
            length,err,ret=inspect(r,R,m,ell)
            phases[(m+length)%6]+=1
            longest=max(longest,length)
            error=max(error,err)
            cases+=int(err!=0)
            if ret:
                hits+=1
                earliest=min(earliest,ret)
            total+=1
        assert set(phases)=={0,1,3,4}, phases
        print("n",n,"tested",total,"max exact steps",longest,"returns",hits,
              "first",earliest if hits else None,"coarse misses",cases,
              "max coarse error",error,"extra 14 bits exact",total)
if __name__=="__main__":
    main()
