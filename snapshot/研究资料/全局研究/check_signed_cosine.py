"""Rational certificate for the 7/20 estimate. No numerical eigenvalues."""
from fractions import Fraction as F
from itertools import product
from math import prod
from check_fractional_returns import rate,decimal

p,q,r=F(416,605),F(81,242),F(27,1210)
Z=p+q+r
u,v,w=p/Z,q/Z,r/Z
rho=F(131,200)
digits=range(-2,3)
prob={0:u,1:v/2,-1:v/2,2:w/2,-2:w/2}


def exact():
    # 1210(p+q cos(2t)-r cos(4t)-x) for x=abs(cos(t)).
    pol=(1210*(p-q-r),-1210,1210*(2*q+8*r),0,-1210*8*r)
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j]+=x*y
        return out
    assert tuple(mul(mul((1,-1),mul((-5,6),(-5,6))),(16,6)))==pol
    assert 0<2*v<1 and u>v+w and sum(prob.values())==1
    # Upper bounds for cosine at multiples of pi/8 using squared radicals.
    assert 14142**2<2*10**8<14143**2
    lo,hi=F(14142,10000),F(14143,10000)
    for lower,upper,A,B in [(923,924,2+lo,2+hi),(707,708,2,2),(382,383,2-hi,2-lo)]:
        assert 4*F(lower,1000)**2<A<=B<4*F(upper,1000)**2
    C=[1000,924,708,383,0,-382,-707,-923,-1000]
    def cosine(n):return F(C[min(n%16,-n%16)],1000)
    f=[u+v*cosine(i)+w*cosine(2*i) for i in range(16)]
    assert min(f)>0
    triples=list(product(digits,repeat=3))
    wt=[prod(prob[k] for k in xs) for xs in triples]
    def cost(a,b,c):
        return sum(m*f[(4*a*x+2*b*y+c*t)%16]*f[(4*a*y+2*b*t)%16]*f[4*a*t%16]
                   for (x,y,t),m in zip(triples,wt))
    triples2=list(product((1,3),range(0,8,2),range(1,16,2)))
    values=[(cost(*q),q) for q in triples2]
    worst,where=max(values)
    assert worst<rho and (1-2*v*v)**3<rho
    assert rho**5*8<1 and rho**13*Z**78*8<1 and p**13*128<1
    # kappa^2=1/(8-4 sqrt 2)
    assert (8-4*hi)*F(327,500)**2>1 and (2*F(327,500)**2)**3<rho
    print("character triple choices",len(values),"max upper",worst,where,decimal(worst))
    print("rho^13 Z^78 * 8",decimal(rho**13*Z**78*8))
    print("p^13 * 128",decimal(p**13*128))


def carries():
    total=valid=forbidden=0
    for g in range(1,9):
        N=1<<g
        for n in product(digits,repeat=g):
            A=sum(x<<i for i,x in enumerate(n))
            B=sum(i*x<<i for i,x in enumerate(n))
            s=((A%N or N)&-(A%N or N)).bit_length()-1
            total+=1
            if B%(1<<s):
                k=((B%N)&-(B%N)).bit_length()-1
                assert k<s
                assert (A*(1<<(g-1-k)))%N==0 and (B*(1<<(g-1-k)))%N==N//2
                forbidden+=1
                continue
            if s:
                assert all(t==0 for t in n[:s-1]) and n[s-1]%2==0
            if s<g:
                b=n[s-1]//2 if s else 0
                d=n[s]+b
                assert d&1
                assert (A>>s)==d+sum(x<<i for i,x in enumerate(n[s+1:],1))
                assert ((B-s*A)>>s)==-b+sum(i*x<<i for i,x in enumerate(n[s+1:],1))
            valid+=1
    print("signed words",total,"compatible",valid,"zero by orthogonality",forbidden)


def high():
    from random import Random
    rnd=Random(7786)
    count=0
    for _ in range(50000):
        j=rnd.randrange(16,85)
        a,h=(j+1)//2,j//2
        i=rnd.randrange(8,h+1)
        lam=rnd.randrange(1,1<<j,2)
        c=(rnd.randrange(0,1<<j,2)+(j-1)%2)
        n=[rnd.randrange(-2,3) for _ in range(j)]
        n[0]=rnd.choice((-1,1))
        d=sum(k<<t for t,k in enumerate(n[:a]))
        m=rnd.randrange(-2,3)
        b=m+sum(t*k<<t for t,k in enumerate(n[:a]))
        N=1<<j
        inv=pow(d,-1,N)
        s=(b*inv)%N
        D=d+sum(n[t]<<t for t in range(a,j))
        B=b+sum(t*n[t]<<t for t in range(a,j))
        assert (pow(D,-1,N)*B-s-inv*(B-b-s*(D-d)))%N==0
        z=[rnd.randrange(-2,3) for _ in range(3)]
        e=d+sum(vv<<(i-p) for p,vv in enumerate(z,2))
        l=b+sum((i-p)*vv<<(i-p) for p,vv in enumerate(z,2))
        ie=pow(e,-1,N)
        for t in range(4):
            j0=i-t
            delta=ie*(c+lam*(j-j0-l*ie))-inv*(c+lam*(j-j0-s))
            pred=-inv*inv*sum((c+lam*(j-j0+i-p-2*s))*vv*(1<<(i-p))
                               for p,vv in enumerate(z,2))
            assert (delta-pred)%(1<<j0)==0
            if t==3:assert delta%(1<<j0)==0
            count+=1
    print("triple phases",count)


if __name__=="__main__":
    exact()
    carries()
    high()
    for lam,z in [(1,162638),(2,179734),(3,186179),(5,191603),(7,193991),(9,195329)]:
        a,b=rate(lam,5,F(7,20))
        assert F(z-1,10**6)<a<=b<F(z,10**6)
        print("rate",lam,decimal(a),z)
