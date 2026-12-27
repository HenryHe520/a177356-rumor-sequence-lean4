"""Rational checks for adaptive alternation and the exact zero reachability counts."""
from fractions import Fraction as F
from random import Random
from itertools import product


def potential(aa, b):
    q=F(1)
    total=static=var=F(0)
    for a in aa:
        assert 0<=a<=1-b
        d=b-(a+b)*q
        h=a*b/(a+b)
        v=d*d*(1/(a+b)-F(1,2))
        assert b*(1-q)-h==((q+d)**2-q*q)/2+v
        total+=q*a
        static+=h
        var+=v
        q+=d
    assert total-static == (1-q)**2/2+var
    return total, static


def enum(aa,b):
    law={(0,0,0):F(1)}
    for a in aa:
        new={}
        for (state,n,t),p in law.items():
            move=b if state else a
            for change,w in [(0,1-move),(1,move)]:
                key=(state^change,n+change*(not state),t+change*state)
                new[key]=new.get(key,F(0))+p*w
        law=new
    assert sum(law.values())==1
    for m in [1,2]:
        e=sum(k[m]*v for k,v in law.items())
        var=sum(k[m]**2*v for k,v in law.items())-e**2
        assert var<=e
        if m==1: assert e==potential(aa,b)[0]


def history():
    checked=extra=0
    for s in range(12,181):
        y=list(range(s))
        hit=[False]+[True]*(s-1)
        for j in range(1,13):
            m=s+j
            y=[(2*z)%m for z in y]
            b=sum(a and not z for a,z in zip(hit,y))
            hit=[bool(z) for z in y]
            if j<=s.bit_length()+1:
                cmp=border=0
                for u in range(1,1<<j,2):
                    f=sum((m-i)<<i for i in range(j) if (u>>i)&1)
                    if f%(1<<j): continue
                    r=f>>j
                    if r>s: continue
                    outer = r==s
                    for k in range(j-1,-1,-1):
                        r=2*r-((u>>k)&1)*(m-k)
                        if r>=m-k: break
                    else:
                        if outer: border+=1
                        else: cmp+=1
                assert b==cmp
                z=s
                for a in range(s+1,m):
                    z=(2*z)%a
                assert border==int(z>0 and (2*z)%m==0)
                extra+=border
                checked+=1
            assert y.count(0)==s-sum(hit)
    print("zero reachability increments",checked,"extra x=s",extra)


def run():
    rng=Random(1516302)
    cnt=0
    for seq in product([0,1,3,5],repeat=5):
        enum([F(a,8) for a in seq], F(3,8))
        cnt+=1
    print("transition tables",cnt)
    m=0
    for _ in range(500):
        b=F(rng.randint(1,10),16)
        A=[F(rng.randint(0,100),rng.randint(1,20)) for _ in range(25)]
        aa=[(1-b)*a/(1+a) for a in A]
        e,v=potential(aa,b)
        bb=b/(1-b)
        h=sum(a*bb/(a+bb) for a in A)
        assert v>=h/(1+bb)**2
        m+=len(aa)
    print("inhomogeneous transitions",m)
    history()


if __name__=="__main__":
    run()
