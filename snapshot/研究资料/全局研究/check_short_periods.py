"""Incomplete periods: collisions of distinct differences and odd moments."""
from collections import Counter,defaultdict
from math import pi,cos,prod
from random import Random
from check_switches import words, record, e

rng=Random(285)
stats=Counter()

def test_kernel():
    for i in range(10000):
        p=1+rng.random()
        x=rng.random()
        w=rng.random() if i%2 else 1.
        avg=sum(((1+w*cos(2*pi*(x+j/4)))/2)**p for j in range(4))/4
        assert avg<=(1+2**(1-p))/4+1e-13
        stats['quarter cycles']+=1
    for b in range(1,10):
        m=1<<b
        for p in (1,1.07,1.5,2):
            W=([rng.random() for _ in range(b)] if p==1.5 else [1.]*b)
            val=0.
            for s in range(m):
                for j in range(1,m,2):
                    T=prod((1+W[i]*cos(2*pi*((j*(s-i)<<(i))%m)/m))/2 for i in range(b))
                    val+=T**p
                    stats['moments']+=1
            assert val/m<=2*((1+2**(1-p))/2)**b+1e-9
            if p==1:
                assert abs(val/m-.5)<1e-10

def test_diff(a,b,r):
    p,m,k=1<<a,1<<b,1<<r
    W=words(a)
    for rep in range(8):
        s0=rng.randrange(p)
        if s0&1:s0^=1
        idx=defaultdict(list)
        for x in range(p):
            idx[(s0*x-W[x])%p].append(x)
        coeff=Counter()
        A=[[] for _ in range(m)]
        for G in idx.values():
            for u in G:
                for v in G:
                    if ((u^v)&1) and ((u^v)%(1<<b)).bit_count()>=.45*b:
                        d=(u-v)%m
                        coeff[d]+=1
                        A[d].append((u,v,(s0*(u-v)-W[u]+W[v])//p,e(rng.random())))
        start=rng.randrange(-2*k,2*k)
        diag=sum(c*c for c in coeff.values())
        avg=0.
        for j in range(1,m,2):
            off=0.
            for d,c in coeff.items():
                for f,B in coeff.items():
                    if d!=f:
                        z=(j*(d-f))%m
                        off+=c*B*min(1,m/(2*k*min(z,m-z)))
            lhs=0.
            for l in range(start,start+k):
                z=sum(v*e((j*(D+l*(u-w))%m)/m)
                      for G in A for u,w,D,v in G)
                lhs+=abs(z)**2
                stats['lifted sums']+=1
            assert lhs/k<=diag+off+1e-7
            avg+=off
            stats['frequency tests']+=1
        assert avg*2/m <= (2*b+2)/k*sum(coeff.values())**2+1e-7

def test_joint():
    for h in range(3,11):
        m=1<<h
        a=(h+1)//2
        n=max(a,(3*h+3)//4)
        total=0
        old=defaultdict(Counter)
        new=defaultdict(Counter)
        W=words(h)
        inv={i:pow(i,-1,m) for i in range(1,m,2)}
        s0=rng.randrange(m)
        for x in range(1,m,2):
            for y in range(0,m,2):
                s=(W[x]-W[y])*inv[(x-y)%m]%m
                j,k,sgn=record(x,y,h)
                new[s][j,k-1]+=2
                u,v=x%(m//2),y%(m//2)
                j0,k0,_=record(u,v,h-1)
                old[s%(m//2)][j0,k0-1]+=2
                stats['formal pairs']+=2
        mass=changes=bad=0
        for i in range(1<<n):
            s=(s0+i)%m
            D=Counter()
            for (j,k),v in old[s%(m//2)].items():
                assert v%4==0
                D[j,k]+=v//2
                D[j,k+1]+=v//4
                D[j+1,k+1]+=v//4
            assert new[s]+new[s^(m//2)]==D
            total+=sum(abs(2*new[s][z]-D[z]) for z in D)
            mass+=sum(new[s].values())
            changes+=abs(sum((-1)**j*v for (j,k),v in new[s].items()))
        print('h n',h,n,'mean mass',round(mass/(m<<n),7),'increment',round(total/(2*m<<n),7),
              'odd/even gap',round(changes/(m<<n),7),flush=True)

if __name__=='__main__':
    test_kernel()
    for a in range(2,8):
        for b in range(max(1,a-2),a+1):
            for r in {(b+1)//2,max(0,b-1)}:
                test_diff(a,b,r)
    test_joint()
    print(dict(stats),'ok')
