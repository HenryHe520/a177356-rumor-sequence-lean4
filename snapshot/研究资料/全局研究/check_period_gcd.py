"""Exact short-depth certificates and signed prefix/return checks for initial periods."""
from collections import Counter
from functools import reduce
from itertools import product
from math import gcd
from random import Random


def phase_table(limit):
    # Each row contains (X,A,j) with Delta=(t X + A)/2^j.  Only one orientation
    # of the last nonzero digit is needed.
    rows=[[]]
    for j in range(1,limit+1):
        Q=1<<j
        rows=[r[:] for r in rows+rows]
        for rest in product((-1,0,1),repeat=j-1):
            eta=(1,)+rest
            X=sum(d<<i for i,d in enumerate(eta))
            A=sum(((j-i)*d)<<i for i,d in enumerate(eta))
            t0=(-A*pow(X,-1,Q))%Q
            assert (t0*X+A)%Q==0
            rows[t0].append((X,A,j))
        stats=Counter()
        others=[]
        for t,row in enumerate(rows):
            h=0
            for a,(x,v,k) in enumerate(row):
                for y,w,l in row[:a]:
                    n=x*w-y*v
                    assert n%(1<<l)==0
                    h=gcd(h,n>>l)
                if h==1:
                    break
            stats[h]+=1
            if h!=1:
                others.append(t-Q)
        print("H",j,"gcd of determinants",dict(sorted(stats.items())),
              "uncertified classes",others if j>=9 else len(others))
        if j==11:
            assert others==[-1026,-2,-1]
        if j<=8:
            compare_real(j,rows)


def compare_real(h,rows):
    Q=1<<h
    for t0,row in enumerate(rows):
        t=8*Q+t0
        expected=reduce(gcd,((t*x+v)>>k for x,v,k in row),0)
        seen={}
        measured=0
        for r in range(1,t+1):
            z=r
            for i in range(t+1,t+h+1):
                z=2*z%i
            if z in seen:
                measured=gcd(measured,r-seen[z])
            else:
                seen[z]=r
        assert expected==measured


def small_bridge(t,d):
    # Strict signed transitions, record a single feasible string per value.
    if d==0:
        return ()
    states={d:()}
    for m in range(t+1,t+4*(t+2)+300):
        nxt={}
        for y,word in states.items():
            s=1 if y>0 else -1
            for bit in (0,s):
                z=2*y-m*bit
                if z==0:
                    return word+(bit,)
                if abs(z)<m:
                    nxt.setdefault(z,word+(bit,))
        states=nxt
    raise ArithmeticError((t,d))


def prefix(b,l):
    d=abs(b)
    w=[]
    m=0
    while m<l or d>=(m<<l):
        m+=1
        cut=m<<l
        bit=int(2*d>=cut)
        w.append(bit)
        d=2*d-bit*cut
        assert 0<=d<=(m+2)<<l
    assert d%(1<<l)==0
    sign=1 if b>0 else -1
    word=tuple(sign*x for x in tuple(w)+small_bridge(m,d>>l))
    i=max(l,len(word))
    assert sum((k*z)<<(i-k) for k,z in enumerate(word,1))==b<<(i-l)
    return word


def constructed():
    rng=Random(177356)
    counts=Counter()
    for a in list(range(64,361))+[511,512,513,1024,2048,4096]:
        suffix=(-1,1)+small_bridge(a+2,a)
        d=a+len(suffix)
        assert sum((k*z)<<(d-k) for k,z in enumerate(suffix,a+1))==0
        l=d-a
        X0=sum(z<<(l-i) for i,z in enumerate(suffix,1))
        for u in [1,3,5,7,101,rng.getrandbits(75)|1]:
            S=u<<a
            b=(-u*X0)%(1<<(l+1))
            heads=[prefix(c,l) for c in (b,b-(1<<(l+1)))]
            P=max(map(len,heads))
            if P>a-2:
                counts["outside sufficient condition"]+=1
                continue
            Ds=[]
            for head in heads:
                word=(0,)+head+(0,)*(a-len(head))+suffix
                assert len(word)==d+1 and abs(word[-1])==1
                value=sum(((S-1+i)*c)<<(d+1-i) for i,c in enumerate(word,1))
                assert value%(1<<(d+1))==0
                Ds.append(value>>(d+1))
            assert (Ds[0]-Ds[1])%(2*u)==1
            assert gcd(S//2,*Ds)==1
            odd=next(x for x in Ds if x%2)
            assert gcd(S//4,(odd+S-1)//2,(odd-S+1)//2)==1
            counts["both start types"]+=1
    print("prefix and return checks",dict(counts))


if __name__=="__main__":
    phase_table(12)
    constructed()
