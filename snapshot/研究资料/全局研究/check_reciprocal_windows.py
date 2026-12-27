"""Integer checks for reciprocal coordinates following a rational approximation."""
from collections import Counter
from itertools import combinations
from math import gcd
from random import Random


def sample(p, q, T, Y, m, h, brute=False):
    # x = p/q + (Y/m)/(qT)^2, T <= |Y/m| < 2T
    assert m*T<=abs(Y)<2*m*T
    inv = pow(p, -1, q) if q>1 else 0
    H = m*T*T
    num, den = p*q*H+Y, q*q*H
    theta_num, theta_den = q*H+inv*Y, q*Y
    hits = set()
    windows = set()
    checks = 0
    for d_abs in range(1, 4*(1<<h)+2):
        d = d_abs if Y>0 else -d_abs
        left = (d*theta_num)//theta_den
        for k in (left,left+1):
            v = q*k-d*inv
            if v<q*T or v>=q*T*(2<<h):
                continue
            u, r = divmod(d+p*v,q)
            assert r==0
            err = abs(v*num-u*den)
            dist = abs(d*theta_num-k*theta_den)
            assert dist==err
            if err>m*q*T:
                continue
            a = (v//(q*T)).bit_length()-1
            assert (1<<a)<=2*d_abs and d_abs<=5*(1<<a)
            for b in range(a+1,h+2):
                if (err<<b)>m*q*T:
                    break
                assert (dist<<b)<=abs(theta_den)
                windows.add((a,b))
                hits.add((u,v,a,b))
                checks+=1
    if brute:
        expected=set()
        for v in range(q*T,q*T*(2<<h)):
            a=(v//(q*T)).bit_length()-1
            u=(v*num+den//2)//den
            err=abs(v*num-u*den)
            for b in range(a+1,h+2):
                if (err<<b)<=m*q*T:
                    expected.add((u,v,a,b))
        assert expected==hits, (expected,hits)
    return windows,checks


def joint(p,q,T,m,tail,h,sign):
    comb=Counter()
    total=0
    for j in range(T,2*T):
        hits,n=sample(p,q,T,sign*(m*j+tail),m,h)
        total+=n
        for a,b in combinations(sorted(hits),2):
            if a[1]<=b[0]:
                comb[a,b]+=1
    return total,comb


def reciprocal_bins(T,m,tail):
    R = 1<<((T.bit_length()-1)//3)
    C=Counter((m*T*T*R//(j*m+tail))%R for j in range(T,2*T))
    assert sum(C.values())==T
    return min(C[k] for k in range(R)),max(C[k] for k in range(R)),T//R


if __name__=='__main__':
    rng=Random(281)
    stats=Counter()
    for _ in range(250):
        q=rng.randrange(1,20)
        p=rng.randrange(q)
        while gcd(p,q)>1:
            p=rng.randrange(q)
        T=1<<rng.randrange(4,8)
        m=11
        Y=rng.choice((-1,1))*rng.randrange(T*m,2*T*m)
        hits,c=sample(p,q,T,Y,m,3,True)
        stats.update(dict(brute=1,denominators=15*q*T,cases=c))
    for p,q,T,m,tail in [(0,1,2048,17,0),(2,7,4096,13,5),
                         (5,12,4096,31,29),(13,27,8192,17,9),
                         (17,41,16384,101,21)]:
        for sign in (-1,1):
            total,pairs=joint(p,q,T,m,tail,5,sign)
            stats.update(dict(inputs=T,hits=total,joint=sum(pairs.values())))
            print('parameters',p,q,T,tail,m,sign,'hits',total,'pairs',
                  sum(pairs.values()),'windows',len(pairs),
                  'fixed',pairs[(0,1),(2,4)],pairs[(0,2),(3,5)],flush=True)
    for w in [12,15,18,21]:
        T=1<<w
        print('bins',T,*reciprocal_bins(T,37,13),flush=True)
    print(stats,flush=True)
