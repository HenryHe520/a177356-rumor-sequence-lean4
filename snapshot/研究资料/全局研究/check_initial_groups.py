"""Exact finite checks of the marked second moments and real trajectory cutoff."""
from collections import Counter
from fractions import Fraction as F
from math import gcd
from functools import cache
import numpy as np

stats=Counter()


def W(x):
    return sum((x & (1<<i))*i for i in range(x.bit_length()))


@cache
def middle(j,q):
    # Opposite parity leaves an odd difference. Reversal preserves the summand.
    n=1<<j
    v=np.arange(1,n,2,dtype=np.int64)
    w=np.array([W(int(x)) for x in v],dtype=np.int64)
    agg=0
    for x in range(0,n,2):
        g=np.gcd(v-x,q)
        agg+=int(g[(w-W(x))%g==0].sum())
        stats['middle_pairs']+=len(v)
    return F(agg,n*n//4*q)


def formal(h,q):
    Q=1<<h
    M=q*Q
    x=np.arange(Q,dtype=np.int64)
    w=np.array([W(int(i)) for i in x],dtype=np.int64)
    sum_n2=0
    result=[0]*(h+1)
    variation=[0]*(h+1)
    for s in range(M):
        f=s*x-w
        r=(-f)%Q
        y=((r+f)//Q)%q
        p=np.bincount(r,minlength=Q)
        sum_n2+=int(p@p)
        for l in range(h+1):
            B=1<<l
            K=B*q
            state=(r*B+(x>>(h-l)))*q+y
            places,c=np.unique(state,return_counts=True)
            result[l]+=int(c@c)
            # L1 distance per occupied tag, then the remaining empty tags.
            p0=p[places//K]
            variation[l]+=int(np.abs(c*K-p0).sum()-p0.sum()+Q*K)
            stats['formal_tag_pairs']+=Q
    assert F(sum_n2,M*Q)==1+F(h,2)
    for l in range(h+1):
        B=1<<l
        K=B*q
        A=sum(middle(j,q) for j in range(1,h-l+1))
        assert F(result[l],M*Q)==1+A/(2*B)
        var=F(K*result[l]-sum_n2,K*M*Q)
        if q&(q-1)==0:
            assert var==1-F(2+l,2*K)
            stats['power_exact']+=1
        tv=F(variation[l],2*M*Q*K)
        assert 1-F(2+h,2*K)<=tv<=1
        assert tv*tv<=K*var/4
        stats['marked_moments']+=1


def tv(cnt,K):
    marginal=Counter()
    for (r,b,u),n in cnt.items():marginal[r]+=n
    diff=sum(abs(v*K-marginal[r])-marginal[r] for (r,b,u),v in cnt.items())
    total=sum(marginal.values())
    return F(total*K+diff,2*total*K)


def real(t,h,l,q):
    B=1<<l
    K=B*q
    s=t+h
    Q=1<<h
    J=(s-Q)//(q*Q)*(q*Q)
    assert J>0
    out=Counter()
    central=Counter()
    formal_count=Counter()
    seen=set()
    switched=0
    for y in range(1,t+1):
        r=y
        x=0
        for i in range(t+1,s+1):
            b,r=divmod(r*2,i)
            x=2*x+b
        a=min(B-1,B*y//t)
        c=B*x//Q
        assert 0<=Q*y-t*x<2*Q+s
        if a!=c:
            assert 0<=(B*y-a*t)*Q<B*(2*Q+s)
            switched+=1
        out[r,a,y%q]+=1
        if 1<=r<=J:
            central[r,c,y%q]+=1
        stats['real_starts']+=1
    for x in range(Q):
        f=s*x-W(x)
        for r in range(1+(-1-f)%Q,J+1,Q):
            y=(f+r)//Q
            assert 1<=y<=t and y not in seen
            seen.add(y)
            formal_count[r,B*x//Q,y%q]+=1
    assert central==formal_count and len(seen)==J
    period=Counter({k:v for k,v in central.items() if k[0]<=Q*q})
    assert tv(period,K)==tv(central,K)
    assert abs(tv(period,K)-tv(out,K))<=F(2*(t-J)+switched,t)
    stats['real_periods']+=1
    stats['real_central_pairs']+=J
    stats['changed_tags']+=switched
    stats['zeros']+=sum(n for (r,_,_),n in out.items() if r==0)


def main():
    for h in range(1,8):
        for q in [1,2,3,4,5,6,7,8,9,12,15,16,21,27,30]:
            formal(h,q)
    for h in range(1,8):
        for q in [1,2,3,5,6,9,15]:
            Q=1<<h
            for l in sorted(set([0,1,h//2,h])):
                for a in [0,1,Q//2,Q-1]:
                    real((q+2)*Q+a,h,l,q)
    for key,v in sorted(stats.items()): print(key,v)
    print('OK')


if __name__=='__main__':main()
