"""Finite checks for the weighted quadratic estimate and the variable scales."""
from check_profile_entropy import advance, odd_rho
from collections import defaultdict
from fractions import Fraction as F
from math import gcd,pi,log2
from cmath import exp
from random import Random

def quadratic(rnd):
    count=0
    for _ in range(700):
        q=rnd.randrange(9,22)
        d=(1 if rnd.getrandbits(1) else -1)*(1+rnd.random())*2**q
        b=rnd.uniform(-1,1)*2**24
        l=(q+2)//2+3
        r=max(1,q-l+rnd.randrange(3))
        lam=2*d/2**(2*l+r)
        assert abs(lam)*2**r<=1/32
        tail=rnd.random()/2**(l+r)
        U=rnd.sample(range(2**l),rnd.randrange(4,21))
        V=rnd.sample(range(2**r),rnd.randrange(2,min(2**r,20)+1))
        def phase(t):
            return exp(2j*pi*(b*t+d*t*t))
        v={y:phase(tail+y/2**(l+r)) for y in V}
        u={x:phase(tail+x/2**l)/phase(tail) for x in U}
        tot=0j
        for x in U:
            for y in V:
                a=phase(tail+x/2**l+y/2**(l+r))
                c=u[x]*v[y]*exp(2j*pi*lam*x*y)
                assert abs(a-c)<3e-7
                tot+=a
                count+=1
        diag=2**l*len(V)
        off=sum(1/(2*abs(lam*(y-z))) for y in V for z in V if y!=z)
        assert abs(tot)**2<=len(U)*(diag+off)+1e-4
    print("quadratic cases",700,"phase identities",count)

def masks():
    total=occ=0
    for b in range(1,5):
        for w in range(1<<b):
            m=11
            data=defaultdict(list)
            for x in range(1<<m):
                mask=sum(((x>>i)&((1<<b)-1)==w)<<i for i in range(m-b+1))
                data[mask].append(x)
            for mask,row in data.items():
                occ+=bool(mask)
                for i in range(m):
                    for l in range(1,m+1-i):
                        words={(x>>i)&((1<<l)-1) for x in row}
                        assert len(words)<=2**(l%b)*(2**b-1)**(l//b)
                        total+=1
    print("fixed mask subwords",total,"nonempty occurrence masks",occ)

def episodes():
    n=25
    N=1<<n
    lengths=defaultdict(int)
    steps=windows=0
    for q in range(3,191,2):
        for p in range(1,q):
            if gcd(p,q)>1:continue
            rho,d=odd_rho(p,q)
            I=round(rho)
            delta=I-rho
            assert delta
            if abs(delta)>=F(1,8):continue
            i=0
            while abs(delta)*(1<<i)<F(1,8):
                i+=1
            assert i<=d<q
            s=N+(-I*pow(p,-1,q)-N)%q
            z=(s*p+I)//q
            r=p
            lengths[i]+=1
            for j in range(i+1):
                assert q*z-(s+j)*r-odd_rho(r,q)[0]==delta*(1<<j)
                u=n-5+i-j
                assert advance(s+j,z,u)[1]==(r<<u)//q
                bits=advance(s+j,z,3*n)[1]
                assert abs(F(q*bits,1<<(3*n))-r)+F(q,1<<(3*n))<=F(1,N)
                if j<i:
                    z,bit=advance(s+j,z,1)
                    assert bit==2*r//q
                    r=2*r%q
                steps+=1
            for J in range(1,i):
                assert all(F(0)<abs((1<<j)*delta)<F(1,8) for j in range(i-J,i))
                assert abs((1<<i)*delta)>=F(1,8)
                windows+=1
    print("directions",sum(lengths.values()),"exit lengths",sorted(lengths.items()))
    print("successive positions",steps,"post-exit windows",windows)

def averaging(rnd):
    tests=0
    for _ in range(1000):
        n=70
        h=[rnd.randint(2,n) for j in range(rnd.randint(1,20))]
        ends=[0]
        for u in h:
            ends.append(ends[-1]+rnd.randint(1,600))
        a=[0]
        for j in range(ends[-1]+2*n):
            a.append(a[-1]+rnd.randrange(2))
        total=0
        for l,r,u in zip(ends,ends[1:],h):
            d=sum(a[j+2*u]-a[j] for j in range(l,r))
            total+=d/u
            assert abs(d-2*u*(a[r]-a[l]))<=2*u*u
        assert abs(total-2*a[ends[-1]])<=2*sum(h)
        tests+=1
    print("averaging tests",tests)

if __name__=="__main__":
    rnd=Random(206)
    quadratic(rnd)
    masks()
    episodes()
    averaging(rnd)
