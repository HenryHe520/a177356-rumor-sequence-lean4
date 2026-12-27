"""Squared discrepancies of prescribed initial digits and pair strata."""
from math import prod,pi,cos
from collections import Counter,defaultdict
from random import Random
from check_switches import words, e
import numpy as np

rng=Random(286)
stats=Counter()

def reverse(x,j):
    return int(format(x,'0%db'%j)[::-1],2)

def layer(x,h):
    m=1<<h
    return sum(i<<i for i in range(h) if x>>i&1)*pow(x,-1,m)%m

def test_small():
    for h in range(4,14):
        n=1<<h
        L=h//4
        X=[[] for _ in range(n)]
        for x in range(1,n,2):
            s=layer(x,h)
            X[s].append(x)
        for D in range(1,min(6,h//2)+1):
            for m in sorted({(D+1)//2,D}):
                for adaptive in [True,False]:
                    def choose():
                        M=sum(1<<i for i in rng.sample(range(h-D,h),m))
                        return M,rng.randrange(n)&M
                    rules=[choose() for _ in range(1<<L)]
                    q=1<<m
                    sections=Counter()
                    energy=num=0
                    diag=0
                    for s,group in enumerate(X):
                        if not group:continue
                        M,A=rules[s%(1<<L) if adaptive else 0]
                        ys=[q*((x&M)==A)-1 for x in group]
                        diag+=sum(u*u for u in ys)
                        energy+=sum(ys)**2
                        num+=sum(u>0 for u in ys)
                        for i,x in enumerate(group):
                            for j,y in enumerate(group):
                                if x!=y:
                                    p=((x-y)&(y-x)).bit_length()-1
                                    assert p>=2 and (x+y)%4==2
                                    if m==D and h-p<=D:
                                        assert ys[i]<0 or ys[j]<0
                                    sections[h-p]+=ys[i]*ys[j]
                                    stats['pairs']+=1
                    assert diag==n//2*(q-1)
                    assert num*q==n//2
                    assert energy==diag+sum(sections.values())
                    stats['rules']+=1

def test_overlap():
    for b in range(3,10):
        m=1<<b
        w=words(b)
        for rep in range(20):
            s=rng.randrange(m)
            D=rng.randrange(1,b)
            z=rng.randrange(1<<D)
            coeff=[rng.random() for _ in range(1<<D)]
            coeff[-1]=-sum(coeff[:-1])
            j=rng.randrange(m)
            value=sum(e(j*((s*x-w[x])%m)/m)*coeff[x>>(b-D)] for x in range(m))/m
            if j%(1<<D)==0:
                assert abs(value)<1e-9
            else:
                t=prod(abs(cos(pi*((j*(s-i)<<i)%m)/m)) for i in range(b-D))
                assert abs(value)<=sum(map(abs,coeff))/(1<<D)*t+1e-9
            stats['frequencies']+=1

def large():
    for h in range(6,22):
        n=1<<h
        X=np.arange(1,n,2,dtype=np.int64)
        v=X.copy()
        for _ in range(3):
            v=(v*(2-v*X))&(n-1)
        assert np.all(v*X%n==1)
        W=np.zeros_like(X)
        for i in range(1,h):
            W+=i*(X&(1<<i))
        S=W*v%n
        Y=np.bincount(S,minlength=n)
        mass=int((Y>0).sum())
        ratios=[]
        for D in sorted({2,h//4,h//2,h-2}):
            q=1<<D
            for A in [0,q-1]:
                chosen=X>>(h-D)==A
                Z=np.bincount(S[chosen],minlength=n)
                assert Z.sum()*q==n//2
                err=q*Z-Y
                variance=(err.astype(np.float64)**2).sum()/n/q**2
                ratios.append((D,A,round(variance*2*q,5),int((Z>0).sum())))
                stats['words']+=n//2
        print('h',h,'active',mass,'D prefix 2q*variance active',ratios,flush=True)

if __name__=='__main__':
    test_small()
    test_overlap()
    large()
    print(dict(stats),'ok')
