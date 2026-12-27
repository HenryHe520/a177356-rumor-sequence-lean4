"""Exact finite checks of the fibre identities, plus entropy diagnostics.
The limiting argument is in 逆向重数与双向信息.md. No third party modules.
"""
from collections import Counter
from functools import lru_cache
from math import log2,prod
from random import Random

def w(c):
    return sum(i*(1<<i) for i in range(c.bit_length()) if c>>i&1)

def direct(h,s,x):
    return (w(x)-s*x)%(1<<h)

def count(j,m,r):
    if j==0:
        return 1
    return hist(j,m%(1<<j),r%(1<<j))

@lru_cache(maxsize=200000)
def hist(j,m,r):
    return sum(count(j-1,m-1,(r+m*c)//2) for c in (0,1) if not (r+m*c)%2)

def exhaust(H):
    maxima=[1]
    checked=0
    for h in range(1,H+1):
        p=1<<h
        W=[w(x) for x in range(p)]
        mass=[0]*p
        best=0
        lo=p
        hi=0
        for s in range(p):
            slots=[(W[x]-s*x)%p for x in range(p)]
            n=Counter(slots)
            for r in range(p):
                assert count(h,s,r)==n[r] and count(h,s-p*2,r+p*3)==n[r]
            best=max(best,max(n.values()))
            lo,hi=min(lo,len(n)),max(hi,len(n))
            for x,y in enumerate(slots):
                mass[x]+=n[y]
            checked+=p
        assert min(mass)==max(mass)==p+h*(p//2)
        maxima.append(best)
        assert all(best<=maxima[h-j]*maxima[j] for j in range(1,h+1))
        print('h',h,'max',best,'support',lo,hi,'mean multiplicity at a fixed word',mass[0]/p)
    print('exact residue tests',checked)
    return maxima

def sh(values):
    data=Counter(values)
    n=sum(data.values())
    return log2(n)-sum(x*log2(x) for x in data.values())/n

def finite_entropy():
    rnd=Random(18421)
    checks=0
    for H in (4,8,16):
        for s in [0,1,-1,7,19,rnd.randrange(1<<H)]:
            groups={}
            for x in range(1<<H):
                groups.setdefault(direct(H,s,x),[]).append(x)
            words=sorted(groups.values(),key=len,reverse=True)[:4]+[rnd.choice(list(groups.values()))]
            for g in words:
                idx=[(x,j) for x in g for j in range(H)]
                def y(x,j,k):
                    return ((x+(x<<H))>>j)% (1<<k)
                for k in range(1,H.bit_length()):
                    a=[(s-j)%(1<<k) for x,j in idx]
                    ys=[y(x,j,k) for x,j in idx]
                    ctx=[(j,x%(1<<j)) for x,j in idx]
                    bins={}
                    for i,(x,j) in enumerate(idx):
                        if j+k<=H:
                            v=direct(k,a[i],ys[i])
                            assert bins.setdefault(ctx[i],v)==v
                    n=len(ys)
                    p=Counter(ys)
                    xp=Counter()
                    for z,c in p.items():
                        for u in range(1<<k):
                            xp[u,direct(k,u,z)]+=c
                    eB=sum(log2(xp[u,direct(k,u,z)]/p[z]) for u,z in zip(a,ys))/n
                    hc=sh(zip(ys,ctx))-sh(ctx)
                    I=sh(ys)+sh(a)-sh(zip(ys,a))
                    rate=log2(len(g))/H
                    assert abs(sh(a)-k)<1e-9
                    assert k*rate-k*(k-1)/H<=hc+1e-9
                    assert hc<=eB+k*(k-1)/H+1e-9
                    assert eB<=I+log2(1+k/2)+1e-9
                    for q in range(2,H//k+1):
                        eq=sh(y(x,j,k*q) for x,j in idx)/(k*q)
                        rhs=sh(ys)/k-eq+1/q+log2(1+k/2)/k+2*(k-1)/H
                        assert rate<=rhs+1e-9
                        checks+=1
    print('entropy inequalities (rounding tolerance 1e-9)',checks)

def scores(K,m,r):
    return [prod(count(j-1,m-1,(r+m*c)//2) if (r+m*c)%2==0 else 0
                 for j in range(1,K+1)) for c in (0,1)]

def verify_predictor(maxima):
    rnd=Random(78462)
    runs=points=0
    for K in range(1,len(maxima)):
        for _ in range(70):
            # Use arbitrary bits as well as true quotient words.
            t=rnd.randrange(20,4000)
            r=rnd.randrange(1,t+1)
            top=1
            P=Q=1
            errors=0
            length=rnd.randrange(K+1,K+65)
            for m in range(t+1,t+length+1):
                b=rnd.randrange(2) if _%2 else int(r*2>=m)
                old=r
                r=2*r-m*b
                if m<t+K: continue
                if m==t+K:
                    start=prod(count(j,m-1,old) for j in range(1,K))
                s=scores(K,m,r)
                assert s==scores(K,m%(1<<K),r%(1<<K))
                a=prod(count(j,m,r) for j in range(1,K+1))
                assert 0<s[b]<=a
                if int(s[1]>s[0])!=b:
                    assert (s[b]<<K)<=a
                    errors+=1
                P*=a; Q*=s[b]; top*=count(K,m,r)
                points+=1
            D=length-K+1
            end=prod(count(j,m,r) for j in range(1,K))
            assert P*start==Q*top*end
            assert (Q<<(K*errors))<=P
            assert (1<<(K*errors))<=maxima[K]**D*prod(maxima[1:K])
            runs+=1
    print('integer predictor tests',runs,'segments',points,'steps')

if __name__=='__main__':
    M=exhaust(10)
    finite_entropy()
    verify_predictor(M)
    print('PASS')
