"""Exact finite identities in the entropy proof. No extrapolation in N."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random


def advance(s, z, h):
    bits = 0
    for i in range(s+1, s+h+1):
        bit = int(2*z > i)
        z = 2*z-bit*i
        assert 1 <= z <= i+1
        bits = 2*bits+bit
    return z, bits


def W(a):
    return sum(j*((a >> j) & 1)*(1 << j) for j in range(a.bit_length()))


def odd_rho(p,q):
    r=p
    a=h=0
    while True:
        d,r=divmod(2*r,q)
        a=(a<<1)+d
        h+=1
        if r==p:break
        assert h<q
    return F(q*(h*a-W(a))+h*p,(1<<h)-1), h


def rhoq(p,q):
    if q&1:
        return odd_rho(p,q)[0]
    if p==0:return F(0)
    return F(p)+rhoq(p%(q//2),q//2)


def slopes():
    even=odd=0
    lengths={}
    mx=0
    for q in range(3,100):
        if (q&(q-1))==0:continue
        for p in range(1,q):
            if gcd(p,q)!=1:continue
            v=rhoq(p,q)
            I=round(v)
            delta=I-v
            assert delta
            if abs(delta)>=F(1,8):continue
            n=16
            N=1<<n
            if q&1:
                i=0
                D=delta
                while abs(D)<F(1,8):
                    D*=2
                    i+=1
                assert i<odd_rho(p,q)[1]<q
                lengths[i]=lengths.get(i,0)+1
                cur=(p<<i)%q
                assert F(1,8)<=abs(D)<F(1,4)
                first=N+(-I*pow(p,-1,q)-N)%q
                for s in range(first,min(first+q*5,2*N),q):
                    z=(s*p+I)//q
                    zm,bits=advance(s,z,i)
                    m=s+i
                    assert bits==(p<<i)//q
                    assert q*zm-m*cur-rhoq(cur,q)==D
                    u=n-5
                    assert advance(m,zm,u)[1]==(cur<<u)//q
                    _,x=advance(m,zm,2*n+12)
                    target=F(cur,q)+D/(q*(m+u))
                    err=abs(F(x,1<<(2*n+12))-target)*N*N
                    assert err<=80
                    mx=max(mx,err)
                    odd+=1
            else:
                h=(N//q).bit_length()-1
                modulus=q<<h
                for A in (0,1,3,(1<<h)-1,(1<<(h-1)),(1<<h)//3):
                    s=N+((q*W(A)-I)*pow(p+q*A,-1,modulus)-N)%modulus
                    assert N<=s<2*N
                    z0,r=divmod((p+q*A)*s+I-q*W(A),modulus)
                    assert not r and 1<=z0<=s-h+1
                    assert advance(s-h,z0,h)==((p*s+I)//q,A)
                    even+=1
    print("odd slope tests",odd,"odd directions by delay",sorted(lengths.items()),
          "max N^2 error",float(mx))
    print("even slope full modulus tests",even)


def directions(rng):
    count=0
    for n in (12,16,23,32,64):
        k=2*(n//6)
        l=2*n-k
        for _ in range(1000):
            s=rng.randrange(1<<n,2<<n)
            z=rng.randrange(1,s+2)
            end,X=advance(s,z,l)
            assert end==(z<<l)-(s+l)*X+W(X)
            # The negative lattice direction is end/s.
            _,tail=advance(s+l,end,n+12)
            assert abs(F(end,s)-F(tail,1<<(n+12))) <= F(l+3,s)
            count+=1
    print("lifted lattice directions",count)


def differential(rng):
    count=0
    worst=0
    for _ in range(12000):
        t=F(rng.randrange(0,1025),1024)
        U=F(rng.randrange(512,3073),1024)
        Y=-t*U
        step=F(1,1<<rng.randrange(10,32))
        a,b,c,v,w=[F(rng.randrange(-40,41),32) for _ in range(5)]
        g11,g12,g21=1+step*b/2,-step*a,step*c
        g22=(1+g12*g21)/g11
        assert g11*g22-g12*g21==1
        u1=g21*Y+g22*U+step*w
        y1=g11*Y+g12*U+step*v
        change=a+b*t+c*t*t-(v+t*w)/U
        err=abs(-y1/u1-t-step*change)/(step**2)
        assert err<=64
        worst=max(worst,err)
        count+=1
    print("determinant-one direction changes",count,"max rescaled remainder",float(worst))


def profiles():
    checked=nonconstant=total=0
    T=4
    for seq in product((-3,0,1,2),repeat=8):
        if sum(seq)>0:continue
        total+=1
        h=[0]
        for i in range(32):h.append(h[-1]+seq[i%8])
        if any(all(h[s+u]-h[s]<T-u for u in range(1,T+1)) for s in range(8)):
            continue
        assert sum(seq)==0
        G={s:max(2*h[s-u]-u for u in range(T+1)) for s in range(4,25)}
        for s in range(4,21):
            assert G[s]==G[s+T]
            if G[s]==2*h[s]:
                assert G[s+T]==2*h[s+T]
                assert h[s]==h[s+T]
        if any(h[s]!=h[s+T] for s in range(8)):nonconstant+=1
        checked+=1
    print("cost arrays",total,"admissible",checked,
          "admissible with nonperiodic input at this lag",nonconstant)
    assert checked and nonconstant


if __name__=="__main__":
    rng=Random(17735653)
    slopes()
    directions(rng)
    differential(rng)
    profiles()
