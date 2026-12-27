"""Exact checks of the triple recursion, low faces, high lifts and subgroup averages."""
from fractions import Fraction as F
from collections import Counter
from functools import cache
from itertools import product
import numpy as np

stats=Counter()


@cache
def W(x):
    return sum((x & (1<<i))*i for i in range(x.bit_length()))


@cache
def P(s,h):
    s%=1<<h
    return np.bincount([(s*x-W(x))%(1<<h) for x in range(1<<h)],minlength=1<<h)


def R(s,h):
    return P(s,h)-np.tile(P(s,h-1),2)


def triple(H):
    prev=F(1)
    for h in range(1,H+1):
        Q=1<<h
        x=np.arange(Q,dtype=np.int64)
        w=np.array([W(i) for i in range(Q)],dtype=np.int64)
        total=sum_g=0
        pair=[0]*h
        for s in range(Q):
            f=(s*x-w)%Q
            p=np.bincount(f,minlength=Q)
            total+=int(sum(p**3))
            powers=[]
            for j in range(h):
                # At a given residue, fix bottom j and read opposite digit j
                # by sorting the joint codes.
                code=(f<<(j+1))+(x% (2<<j))
                cnt=Counter(code.tolist())
                d=np.fromiter((cnt[v^(1<<j)] for v in code.tolist()),dtype=np.int64,count=Q)
                powers.append(d)
                stats['first_difference_words']+=Q
            assert np.array_equal(sum(powers)+1,p[f])
            sum_g+=int(powers[0].sum())
            for j in range(1,h):
                z=int(powers[0]@powers[j])
                pair[j]+=z
                assert not (j%2 and z)
                if h<=5:
                    direct=0
                    for a,b,c in product(range(Q),repeat=3):
                        if (a-b)%2 and (a-c)%(2<<j)==1<<j and f[a]==f[b]==f[c]:direct+=1
                    assert direct==z
                    stats['direct_triples_checked']+=Q**3
        T=F(total,Q*Q)
        assert F(sum_g,Q*Q)==F(1,2)
        assert T-prev==3*(F(1,2)+F(sum(pair),Q*Q))
        prev=T
        print('h',h,'third',T,'var_over_h2',(T-(1+F(h,2))**2)/(h*h))
        stats['third_moments']+=1


def lift():
    for h in range(2,9):
        a=(h+1)//2
        b=h-a
        A,B=1<<a,1<<b
        for s in range(A*B):
            c,s0=divmod(s,A)
            ref=R(s0-a,b)
            est=np.zeros(A*B,dtype=np.int64)
            for u in range(A):
                d,v0=divmod(s0*u-W(u),A)
                est[v0::A]+=np.roll(ref,c*u+d)
            assert np.array_equal(est,R(s,h))
            stats['high_lift_values']+=A*B
        for j in range(h):
            n=1<<j
            for s in range(1<<h):
                est=np.zeros(1<<h,dtype=np.int64)
                for u in range(n):
                    d,v=divmod(s*u-W(u),n)
                    est[v::n]+=np.roll(R(s-j,h-j),d)
                assert np.array_equal(est,R(s,h))
                stats['subgroup_lifts']+=1


def faces():
    for p in range(1,7):
        m=1<<p
        tally=0
        for a,b,c in product(range(m),repeat=3):
            d=(b+c-a)%m
            if (W(a)+W(d)-W(b)-W(c))%m:continue
            for i in range(p-1):
                assert (a&(1<<i))+(d&(1<<i))==(b&(1<<i))+(c&(1<<i))
            tally+=1
        assert tally==8*6**(p-1)
        stats['additive_faces']+=tally
    for u0,u1,u2,u12 in product(range(9),repeat=4):
        w=u1+u2-u12
        h1=u12-u2
        h2=u12-u1
        assert w+h1==u1 and w+h2==u2 and w+h1+h2==u12
        assert w-u0==-(u0+u12-u1-u2)
        stats['face_directions']+=1


def average(f,steps):
    n=len(f)
    if not steps:return F(sum(f),n)
    k=steps[0]
    vals=(average([int(f[i])*int(f[(i+t)%n]) for i in range(n)],steps[1:]) for t in range(0,n,k))
    return sum(vals,F(0))/(n//k)


def subgroups():
    for h in range(1,5):
        for s in range(1<<h):
            f=[int(a) for a in R(s,h)]
            for j in range(h):
                assert average(f,[1<<j])==0
            for d in [2,3]:
                unrestricted=average(f,[1]*d)
                equal=[average(f,[1<<j]*d) for j in range(h)]
                for js in product(range(h),repeat=d):
                    observed=average(f,[1<<j for j in js])
                    assert 0<=unrestricted<=observed<=equal[max(js)]
                    assert observed<=unrestricted*(1<<sum(js))
                    stats['subgroup_comparisons']+=1


if __name__=='__main__':
    faces()
    lift()
    triple(9)
    subgroups()
    for key,v in sorted(stats.items()):print(key,v)
    print('OK')
