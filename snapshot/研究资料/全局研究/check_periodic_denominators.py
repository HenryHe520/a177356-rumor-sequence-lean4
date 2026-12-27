"""Finite odd denominators of periodic tails in the weighted binary series."""
from math import gcd, lcm
from fractions import Fraction as F
from functools import cache
from collections import Counter, defaultdict
from pathlib import Path
import argparse

@cache
def factors(n):
    assert n%2
    out={}
    i=3
    while i*i<=n:
        while n%i==0:
            out[i]=1+out.get(i,0)
            n//=i
        i+=2
    if n>1:
        out[n]=1
    return out

def divisors(n):
    out=[1]
    for r,e in factors(n).items():
        out=[a*r**j for a in out for j in range(e+1)]
    return sorted(out)

def odd(n):
    return n//(n&-n)

@cache
def lift(p):
    x=pow(2,p-1,p*p)
    h=1
    while x==1:
        h+=1
        x=pow(2,p-1,p**(h+1))
    return h

def possible(D):
    x=1
    for p,e in factors(D).items():
        if e>lift(p):
            x*=p**(e-lift(p))
    y=x
    while x>1:
        x=lcm(*(odd(p-1) for p in factors(x)))
        y=lcm(x,y)
    return y

def denominators(N):
    return {q for D in range(3,N+1,2) for q in divisors(possible(D)) if q>1}

def enumerate_data(N):
    qs=denominators(N)
    data=defaultdict(Counter)
    num=0
    tests=0
    for q in sorted(qs):
        seen=set()
        for a in range(1,q):
            if a in seen or gcd(a,q)!=1:
                continue
            seq=[]
            b=a
            V=0
            while True:
                seq.append(b)
                seen.add(b)
                V=2*V+2*b
                b=2*b%q
                if b==a:
                    break
            num+=1
            h=len(seq)
            J=F(V,(1<<h)-1)
            B=J.denominator
            free=1
            for p,e in factors(q).items():
                if B%p:
                    free*=p**e
            Ds=[B*(q//free)*d for d in divisors(free)]
            assert set(Ds)=={(q*B)//gcd(q,J.numerator+i*a*B) for i in range(q)}
            # Independent check from one period of the actual digits.
            X=sum((2*c//q)<<(h-1-i) for i,c in enumerate(seq))
            assert X*q==a*((1<<h)-1)
            W=sum((2*c//q)*(i+1)<<(h-1-i) for i,c in enumerate(seq))
            assert J == F(q*W+h*a,(1<<h)-1)
            tests+=1
            for D in Ds:
                if D<=N:
                    assert possible(D)%q==0
                    data[D][q,a,h,B]=h
    return qs,data,num,tests

def report(N,save):
    qs,data,num,tests=enumerate_data(N)
    print('bound', N, 'candidate q',len(qs),'maximum',max(qs),'orbits',num)
    print('all phase checks',tests)
    print('target denominators > 1',len(data))
    print('D <= 1000 with q lists')
    for D,row in sorted(data.items()):
        if D>1000:break
        print(D,sorted(set(q for q,a,h,B in row)))
    print('D up to limit',sorted(data))
    print('largest attained q',max(q for row in data.values() for q,a,h,B in row))
    print('largest period',max(h for row in data.values() for q,a,h,B in row))
    if save:
        path=Path(__file__).with_name(f'periodic_denominators_{N}.tsv')
        with path.open('w',encoding='ascii',newline='\n') as f:
            print('D','q','least_numerator','period','B',sep='\t',file=f)
            for D,row in sorted(data.items()):
                for q,a,h,B in sorted(row):
                    print(D,q,a,h,B,sep='\t',file=f)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--limit',type=int,default=10000)
    p.add_argument('--save',action='store_true')
    args=p.parse_args()
    report(args.limit,args.save)
