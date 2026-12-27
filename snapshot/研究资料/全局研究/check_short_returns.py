"""Exact tests of the prefix, grid crossing and expansion for short returns.
The scales are varied to exercise each case; no asymptotic constants are inferred.
"""
from fractions import Fraction as F
from random import Random
from collections import Counter
import numpy as np
import math
stats=Counter()
errors=Counter()
random=Random(625814)


def digits(w, n):
    return [(w>>(n-i))&1 for i in range(1,n+1)]


def value(w,n):
    return sum(i*(w&(1<<(n-i))) for i in range(1,n+1))


def crossing(B,T,y,h,r,x,d,H,k):
    A=x>>(h-d)
    D=value(A,d)
    M=B+d
    Z=(y<<d)-B*A-D
    u=T-B
    S=1<<(h-d)
    a=F(x%S,S)
    rho=F(value(x%S,h-d),S)
    assert (y<<d)==T*A+D+(T+d)*a+rho+F(r,S)
    assert F((y<<d)-2-abs(r),T+d)-1<=A<=F((y<<d)+abs(r),T)
    U=F(Z-A*u,M)
    assert U-a==(u*a+rho+F(r,S))/M
    stats['prefix_equations']+=1
    Q=1<<k
    if int(a*Q)!=math.floor(U*Q):
        assert min(U*Q-math.floor(U*Q),math.ceil(U*Q)-U*Q)<=Q*abs(a-U)
        stats['grid_crossings']+=1
        return
    P=1<<(H-d)
    trunc=F(value(int(a*Q),k),Q)
    assert 0<=rho-trunc<=F(k+2,Q)
    main=P*U-F(P*(Z*u-A*u*u),M*M)-F(P,M)*trunc
    err=F(P*(Z-A*u)*u*u,M*M*(M+u))-F(P,M+u)*(rho-trunc+F(r,S))+F(P*u,M*(M+u))*trunc
    assert P*a==main+err and (P*a).denominator==1
    lead=F(y<<H,B**3)
    linear=F(-P*A,M)-F(P*Z,M*M)
    altered=lead*u*u+linear*u+F(P*Z,M)-F(P,M)*trunc
    assert altered-main==(lead-F(P*A,M*M))*u*u
    stats['quadratic_remainders']+=1


def samples():
    for n in range(3,14):
        N=1<<n
        l=max(1,n//4)
        d=2*n-l
        H=3*n+1
        L=1<<l
        for _ in range(1100):
            T=N+random.randrange(N)
            B=T//L*L
            y=random.randrange(1,min(N,10))
            z,x=y,0
            for h in range(1,H+1):
                bit,z=divmod(2*z,T+h)
                x=x*2+bit
                if bit:
                    assert x*T+value(x,h)+z==y<<h
                    stats['positive_last_bits']+=1
                if h>=d and random.randrange(H-d+1)==0:
                    crossing(B,T,y,h,z,x,d,H,random.randrange(1,n+3))
                    if not bit:
                        # Flip the last zero. The terminal remainder becomes signed.
                        crossing(B,T,y,h,z-T-h,x+1,d,H,random.randrange(1,n+3))
                        stats['signed_flips']+=1
    for n in [30,64,100,250,512]:
        N=1<<n
        l=n//4
        d=2*n-l
        H=3*n+n//50
        L=1<<l
        for _ in range(45):
            T=N+random.randrange(N)
            B=T//L*L
            x,z=0,random.randrange(1,9)
            y=z
            h=random.randrange(d,H+1)
            for i in range(1,h+1):
                b,z=divmod(z<<1,T+i)
                x=x*2+b
            crossing(B,T,y,h,z,x,d,H,l+n//50+(n+199)//200)


def dft():
    theta=.25*math.log2(2+math.sqrt(2))
    print('theta',theta,'quadratic exponent margin',.125-.275*theta)
    assert theta<.444
    for k in range(1,12):
        Q=1<<k
        weight=np.array([value(a,k) for a in range(Q)])
        freq=np.arange(Q)
        for _ in range(30):
            v=random.uniform(-100,100)
            code=np.exp(2j*np.pi*v*weight/Q)
            direct=np.fft.fft(code)/Q
            prod=np.ones(Q)
            for i in range(1,k+1):
                prod*=np.abs(np.cos(np.pi*(v*i-freq)/(1<<i)))
            errors['cos_factor']=max(errors['cos_factor'],float(np.max(np.abs(np.abs(direct)-prod))))
            assert np.abs(direct).sum()<=math.sqrt(2)*Q**theta+1.e-9
            stats['fourier_values']+=Q
            M=random.randrange(2,300)
            idx=np.arange(M)
            true=np.fft.fft(code[Q*idx//M])/M
            assert np.abs(true).sum()<=10*math.log(2*M)*Q**theta
            # Reconstruct one lifted character, including even M.
            b=random.randrange(Q)
            val=np.exp(2j*np.pi*b*(Q*idx//M)/Q)
            lifted=np.exp(2j*np.pi*(b*idx/M-(b/Q)*(Q*idx%M)/M))
            errors['grid_character']=max(errors['grid_character'],float(np.max(np.abs(lifted-val))))
            stats['even_grid' if M%2==0 else 'odd_grid']+=M
    assert max(errors.values())<1.e-8


if __name__=='__main__':
    samples()
    dft()
    for name,val in sorted(stats.items()):
        print(name,val)
    for name,val in sorted(errors.items()):
        print('max_float_error',name,'%.3g'%val)
    print('all checks passed')
