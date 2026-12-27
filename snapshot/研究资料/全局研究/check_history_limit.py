"""Exact finite checks at the second and fourth moments, plus short weight checks."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
import numpy as np
from check_triple import W,R,P

stats=Counter()


@cache
def table(h):
    return np.stack([R(s,h) for s in range(1<<h)])


@cache
def correlations(s,b):
    a=R(s,b)
    return np.array([a@np.roll(a,k) for k in range(1<<b)],dtype=np.int64)


def conditional(h,b):
    l=h-b
    K,J=1<<b,1<<l
    t=table(h).reshape(K,J,K,J)
    true=(t*t).sum(axis=(0,2))
    for s0 in range(J):
        C=correlations(s0-l,b)
        comps=defaultdict(list)
        for u in range(J):
            d,v=divmod(s0*u-W(u),J)
            comps[v,u%K].append(-d)
        expected=np.zeros(J,dtype=np.int64)
        sections=defaultdict(list)
        for (v,u),points in comps.items():
            mass=sum(C[(i-j)%K] for i,j in product(points,repeat=2))
            sections[v].append((u,mass))
            expected[v]+=mass*K
            stats['inner_pairs']+=len(points)**2
        assert np.array_equal(true[s0],expected)
        stats['conditional_variances']+=J
        if b==h//3:
            # Recompute the two-pair terms by summing the high-variable rows
            # over every group with a common slope.
            for v,groups in sections.items():
                pieces={}
                for u,x in groups:
                    part=np.zeros((K,K),dtype=np.int64)
                    for d in comps[v,u]:
                        for c in range(K):
                            part[c]+=np.roll(R(s0-l,b),u*c-d)
                    pieces[u]=part
                assert np.array_equal(sum(pieces.values()),t[:,s0,:,v])
                for (x,X),(y,Y) in product(groups,repeat=2):
                    if (x-y)%2==0:continue
                    lhs=(pieces[x]**2*pieces[y]**2).sum()
                    assert lhs==X*Y
                    stats['two_pair_terms']+=1


def fourth(h):
    t=table(h)
    n=1<<h
    lower=table(h-1)
    total=0
    mixed=0
    for s in range(n):
        A=np.zeros(n,dtype=np.int64)
        A[::2]=lower[(s-1)%(n//2)]
        B=np.roll(A,s)
        assert np.array_equal(A+B,t[s])
        total+=int(np.sum(A**4+B**4))
        mixed+=int(np.sum(A*B*(4*A*A+6*A*B+4*B*B)))
        stats['fourth_cells']+=n
    assert total==4*int((lower**4).sum())
    assert total+mixed==int((t**4).sum())


def exponent_rules():
    # Integer test for the exceptional congruence when there is a non-target term.
    for d in [18,24,30,42]:
        L=6
        for shift in [0,1]:
            positions=list(range(d-shift,d//2-1,-L))
            for i in range(min(positions),d+1):
                for flags in product([-1,0,1],repeat=len(positions)):
                    if not any(k!=i and e for k,e in zip(positions,flags)):continue
                    for z in range(-13,14):
                        a=(z<<(d-i))+sum(e<<(d-k) for k,e in zip(positions,flags))
                        b=((i*z)<<(d-i))+sum((k*e)<<(d-k) for k,e in zip(positions,flags))
                        if a==0:
                            assert b%(1<<(d-1))
                            stats['constant_resonances_excluded']+=1
                        else:
                            assert (a&-a)<=1<<(d//2+4)
                        stats['harmonic_tests']+=1


def tilted():
    for d,n in [(5,3),(7,3),(8,4)]:
        J=n+d
        for s in range(1<<J):
            x=np.arange(1,1<<J,2,dtype=np.int64)
            T=np.ones(len(x))
            B=np.ones(len(x))
            Q=np.ones(len(x))
            for i in range(1,J+1):
                m=s-J+i
                c=np.cos(np.pi*2*((m*x)%(1<<i))/(1<<i))
                if i<=d:
                    Q*=1+c
                    if m%2 and i>=3:T*=1+0.25*c
                else:B*=1+c
            assert abs(T.mean()-1)<1e-10
            p=R(s,J)
            assert abs((Q*B).mean()-2*float(p@p)/(1<<J))<1e-9
            if np.min(Q)>1e-14 and B.sum()>1e-12:
                mean=(B*T).mean()
                rhs=mean*np.exp(np.mean(B*T*np.log(Q/T))/mean)
                assert (Q*B).mean()>=rhs-1e-9
                stats['Jensen_float']+=1
            stats['weight_products_float']+=1


if __name__=='__main__':
    for h in range(2,10):
        fourth(h)
        for b in range(1,h//2+1):conditional(h,b)
    exponent_rules()
    tilted()
    for name,value in sorted(stats.items()):print(name,value)
    print('OK')
