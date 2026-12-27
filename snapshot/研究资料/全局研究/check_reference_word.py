"""Integer checks for the reference-word history filter."""
import numpy as np
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def W(x):
    return sum(i*(x&(1<<i)) for i in range(x.bit_length()))

@lru_cache(None)
def M(h,a,r):
    Q=1<<h
    e=1-2*(a&1)
    vals=Counter(((W(x)-W(a)-r)*pow(x-a,-1,Q))%Q
                 for x in range((a+e)%4,Q,4))
    return tuple(vals[t] for t in range(Q))

def identities():
    total=condition=lift=diagonal=0
    for h in range(2,10):
        Q=1<<h
        for a in range(Q):
            for r in [0,1,Q//2,11]:
                tab=M(h,a,r)
                assert sum(tab)==Q//4
                e=1-2*(a&1)
                if not r:assert tab[0]>=1
                if h==2:continue
                parent=M(h-1,a,r)
                for j,(u,v) in enumerate(zip(tab,tab[Q//2:])):
                    assert u+v==2*parent[j]
                    condition+=1
                s=(a+13*r)%Q
                assert tab[s]==sum((s*(x-a)-W(x)+W(a)+r)%Q==0
                                   for x in range((a+e)%4,Q,4))
                total+=1
                b=h//2
                n=h-b
                s0=s%(1<<n)
                c=s>>n
                found=0
                for u in range((a+e)%4,1<<n,4):
                    v=s0*(u-a)-W(u)+W(a)+r
                    if v%(1<<n): continue
                    d=-c*(u-a)-(v>>n)
                    found+=sum(((s0-n)*x-W(x)-d)%(1<<b)==0 for x in range(1<<b))
                    lift+=1
                assert found==tab[s]
                diagonal+=found
    print("direct count checks, two lifts, high blocks, positive codes",total,condition,lift,diagonal)

def trajectories():
    total=join=comp=a0=a1=0
    for T in range(183,381):
        for g in range(4):
            v=np.arange(1,T-g+1,dtype=np.int32)
            initial=np.zeros_like(v)
            for m in range(T-g+1,T+1):
                initial=2*initial+(2*v)//m
                v=(2*v)%m
            paths=[v]
            for m in range(T+1,T+8):paths.append((2*paths[-1])%m)
            for y in {1,2,3,T//3,T//2,T//2+1,T-1,T}:
                a=0
                r=y
                raw=initial.copy()
                prior=paths[0]==r
                for j in range(1,8):
                    s=T+j
                    a=2*a+(2*r)//s
                    r=2*r%s
                    raw=2*raw+(2*paths[j-1])//s
                    q=1<<(j+g)
                    if j+g>=2 and 1<=r<=s-q:
                        e=1-2*(a&1)
                        good=(paths[j]==r)&(((raw-a-e)%4)==0)
                        assert not (good&prior).any()
                        assert good.sum()==M(j+g,a,y<<j)[s%q],(T,g,y,j)
                        join+=good.sum()
                        total+=1
                        if min(r,s+2-r)>2*q:
                            idx=np.nonzero(good)[0]
                            start=T-g+2-(idx+1)
                            assert np.all((3<=start)&(start<T-g))
                            for m in range(T-g+1,s+1):
                                start=2*start%m
                                assert np.all((3<=start)&(start<m))
                            assert np.all(start+r==s+2)
                            comp+=len(idx)
                        if a&1:a1+=good.sum()
                        else:a0+=good.sum()
                    prior=paths[j]==r
    print("terminal checks, accepted joins, complemented joins, final reference 0/1",total,join,comp,a0,a1)

if __name__=="__main__":
    identities()
    trajectories()
