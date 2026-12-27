"""Exact finite-horizon checks for random truncations against fixed paths."""
import itertools
from fractions import Fraction
from math import log, exp


def valuation_small(k=7,hmax=100):
    # Count the minimum fibre after fixing all digits except denominator <=2^k.
    def a(t,h):
        n=1<<k
        freq=[1]+[0]*(n-1)
        for j in range(1,h+1):
            u,r=divmod((t+j)<<k,1<<j)
            if not r:
                u%=n
                freq=[x+freq[(i-u)%n] for i,x in enumerate(freq)]
        return min(v for v in freq if v)
    mean=Fraction(sum(a(t,k) for t in range(1<<k)),1<<k)
    for h in range(k+1,hmax+1):
        increase=0
        for i in range(1<<k):
            t=(i<<(h-k))-h
            increase+=a(t,h)-a(t,h-1)
        mean+=Fraction(increase,1<<h)
    assert mean==Fraction(239743962078533742267398843021,79228162514264337593543950336)
    print('restricted minimum',mean,'half',float(mean/2),flush=True)


def step(x,n,e=0):
    return 2*x+e-n*int(2*x+e>=n)


def output(x,i,h):
    for n in range(i+1,i+h+1):
        x=2*x%n
    return x


def born(t,m,r,h):
    z={t:r}
    for i in range(t+1,m+h+1):
        z[i]=2*z[i-1]%i
    return {i:{a for a in range(i) if output(a,i,h)==z[i+h]} for i in range(t,m+1)}


def avoid(t,m,r,h,start,verify=False):
    v=born(t,m,r,h)
    # Uniform integer part and t bits together. Two exceptional states included.
    u=[1,1]
    logest=0
    for i in range(1,m+1):
        w=[0]*(i+2)
        for y,count in enumerate(u):
            for e in (0,1):
                w[step(y,i,e)]+=count
        u=w
        if i>=start:
            for a in v[i]:
                u[a]=0
            logest+=len(v[i])/(2*i)
    if verify:
        brute=0
        for a in range(1<<(m+1)):
            x=a>>m
            for i in range(1,m+1):
                x=step(x,i,(a>>(m-i))&1)
                if i>=start and x in v[i]:
                    break
            else:
                brute+=1
        assert brute==sum(u)
    return sum(u)/(1<<(m+1)),exp(-logest)


def audit():
    n=0
    for t,m in ((3,11),(5,12),(7,13)):
        for r,h in itertools.product(range(t), (0,1,2,3)):
            avoid(t,m,r,h,t+1,True)
            n+=1
    print('direct enumerations',n,flush=True)
    steps=0
    for h in range(5):
        for t in range(48,136,3):
            for r in (0,1,t//3,t-1):
                v=born(t,t+5,r,h)
                for i in range(t,t+5):
                    for a in v[i]:
                        assert step(a,i+1,0) in v[i+1]
                        if 1<<(1+h+2)<i:
                            assert step(a,i+1,1) not in v[i+1]
                    for g in range(1,t+5-i+1):
                        if 1<<(g+h+2)>=i:continue
                        for a in v[i]:
                            for bits in itertools.product((0,1),repeat=g):
                                x=a
                                for k,e in enumerate(bits,i+1):
                                    x=step(x,k,e)
                                assert (x in v[i+g])==(not any(bits))
                                steps+=1
    print('short continuations',steps,flush=True)


if __name__=='__main__':
    valuation_small()
    audit()
    for h in (0,2,5):
        for r in (0,1,369,510):
            p,q=avoid(512,1024,r,h,528)
            print('depth',h,'start',r,'true',round(p,8),'main term',round(q,8),flush=True)
    print('OK')
