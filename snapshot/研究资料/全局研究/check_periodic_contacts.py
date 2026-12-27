"""Exact checks of the periodic contact formula and the spacing argument."""
from math import gcd,lcm
from collections import Counter
from random import Random
from fractions import Fraction as F

def nu2(p):
    return (p&-p).bit_length()-1

def W(x):
    return sum(j<<j for j in range(x.bit_length()) if (x>>j)&1)

def values(t,h):
    n=1<<h
    return [(x*t-W(x))%n for x in range(n)]

def small(e):
    n=1<<e
    c=d=r=0
    sums={}
    for t in range(n):
        u=values(t,e)
        even,odd=Counter(u[::2]),Counter(u[1::2])
        m=[even[y]+odd[y] for y in u]
        b=[(even if i&1 else odd)[y] for i,y in enumerate(u)]
        c+=min(m);d+=min(b);r+=sum(m)
        sums[t]=(m,b)
    assert r*2==n*n*(2+e)
    if e<=6:
        print("e L minB bound16 mixed",e,F(c,n),F(d,n),F(c+(16-e)*d,n),
              (F(c,n)+F(r,n*n))/2,flush=True)
    return sums

def block(bits,i,h):
    x=0
    for j in range(i-h+1,i+1):x=2*x+bits[j%len(bits)]
    return x

def compare(h,tables):
    n=1<<h
    hist=[]
    for i in range(n):
        u=values(i,h)
        a=Counter(u)
        hist.append([a[x] for x in u])
    rng=Random(700+h)
    count=0
    for p in range(1,97):
        e=nu2(p)
        if e>h:continue
        for _ in range(3):
            bits=[rng.randrange(2) for _ in range(p)]
            offset=rng.randrange(n)
            period=lcm(n,p)
            observed=sum(hist[(i+offset)%n][block(bits,i,h)] for i in range(period))
            if e==0:predicted=F(2+h,2)
            else:
                total=0
                for i in range(p):
                    m,b=tables[e][(i+offset)%(1<<e)]
                    x=block(bits,i,e)
                    total+=m[x]+(h-e)*b[x]
                predicted=F(total,p)
            assert predicted*period==observed
            count+=1
    print("period check",h,count,flush=True)

def spacing(limit):
    count=0;large=0
    for b in range(3,limit+1,2):
        p=1;ret=2
        while ret!=1:
            p+=1;ret=2*ret%b
        e=nu2(p);g=b//gcd(b,p)
        assert g>1<<e
        if e>=6:large+=1
        for a in (1,b-1):
            # rho(a/b)=sum_{j>=0} fractional_part(2^j a/b)2^-j.
            rem=a
            bits=0
            for j in range(p):
                bits=2*bits+rem
                rem=2*rem%b
            assert rem==a
            rho=F(2*bits,b*((1<<p)-1))
            xi=-rho-F(37*a,b)
            assert (((1<<p)-1)*xi+F(p*a,b)).denominator==1
            assert ((2**(p*g)-1)*xi).denominator==1
            count+=1
    print("fraction tests",limit,count,"large",large)

if __name__=="__main__":
    tables={e:small(e) for e in range(1,7)}
    for h in (5,7,9):compare(h,tables)
    spacing(1001)
