"""Finite congruence tests for shifted terminal layers and the averaged cut."""
from collections import Counter
from math import gcd
from functools import cache
import numpy as np
from check_triple import W,P

stats=Counter()


@cache
def N(h,r):
    Q=1<<h
    return np.bincount([((W(x)-r)*pow(x,-1,Q))%Q for x in range(1,Q,2)],minlength=Q)


def shifted_counts():
    for h in range(1,13):
        Q=1<<h
        for r in [-7,0,1,2,11]:
            a=N(h,r)
            assert int(a.sum())==Q//2
            if h>=2:
                assert np.array_equal(a[:Q//2]+a[Q//2:],2*N(h-1,r))
            if h>=2 and r==1:assert not np.any(a%2)
            for D in [2,3,5,10,17,32]:
                b=sum(np.roll(a,-d) for d in range(D))
                l=int((2*b-D)@(2*b-D))
                u=D*int((2*a-1)@(2*a-1))
                for d in range(1,D):
                    v=int((2*a-1)@np.roll(2*a-1,-d))
                    u+=2*(D-d)*v
                    stats['shifted_products']+=Q
                assert l==u
                stats['interval_variances']+=1


def cuts():
    for h in range(4,13):
        Q=1<<h
        for b in range(2,h//2+1):
            m=1<<b
            img=np.array([np.count_nonzero(P(s,b)) for s in range(m)])
            for r in [0,1,2,5]:
                true=np.count_nonzero(N(h,r))
                scale=(2 if r==1 else 1)
                out=0
                for l in range(b,h-b+1):
                    w=N(l,r)
                    sum1=int(w@np.resize(np.roll(img,l),1<<l))
                    sum2=int(N(b,r)@np.roll(img,l))<<(l-b)
                    assert sum1==sum2
                    assert true*scale*(m<<l)<=sum1*Q
                    out+=sum2>>(l-b)
                    stats['cut_upper_bounds']+=1
                z=sum(np.roll(N(b,r),-l) for l in range(b,h-b+1))
                assert int(z@img)==out
                stats['averaged_cuts']+=1


def exceptional():
    for s in range(-15,16):
        for a in range(1,32,2):
            for d in range(1,26):
                for sign in [-1,1]:
                    nu=gcd(1+sign*a,d)&-gcd(1+sign*a,d)
                    v=np.array([(1+sign*a)*(s-90+i)+sign*a*d for i in range(1,91)])
                    assert (v%nu==0).all()
                    for k in range(1,6):
                        assert int((v%(nu<<k)==0).sum())<=90//(1<<k)+1
                        stats['valuation_windows']+=1


if __name__=='__main__':
    shifted_counts()
    cuts()
    exceptional()
    for k,n in sorted(stats.items()): print(k,n)
    print('OK')
