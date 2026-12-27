"""Sparse binary layer checks with all allowed integer continuations."""
from random import Random
from math import isqrt
from itertools import product
from collections import Counter

def W(x):
    return sum(i<<i for i in range(x.bit_length()) if (x>>i)&1)
def take(u,k,h,L):return (u>>(L-k-h))&((1<<h)-1)

def path(M,v,L,rng):
    vals=[v]
    u=0
    for i in range(1,L+1):
        s=M+i
        a=2*vals[-1]
        if a==s+1:
            b=rng.randrange(2)
        else:
            b=int(a>s+1)
        z=a-b*s
        assert 1<=z<=s+1
        vals.append(z)
        u=u*2+b
    return vals,u

def allowed_word(u,L):
    return all(((u>>i)&7) not in (2,5) for i in range(L-2))

def legal_walk(M,v,L):
    paths=[(v,0)]
    for i in range(1,L+1):
        s=M+i
        paths=[(2*x-b*s,2*u+b) for x,u in paths for b in (0,1) if 1<=2*x-b*s<=s+1]
    return {u for x,u in paths}

def sparse_cases(rng):
    total=0
    for n in [6,12,19,31,60,97,121,256]:
        J=4
        L=(J+1)*n
        for it in range(32):
            h=rng.randrange(1,n//3+1)
            b1,b2=rng.sample(range(h,n),2)
            A=rng.choice([3,5,7,9])
            c1,c2=rng.choice([(-1,1),(1,-3),(5,1),(-2,-1)])
            c0=rng.randrange(-9,10)
            M=(A<<n)+(c1<<b1)+(c2<<b2)+c0
            v=rng.choice([1,M,M+1,rng.randrange(1,M+2),(M+1)//2+1])
            z,u=path(M,v,L,rng)
            for t in range(n):
                for j in range(J-1):
                    pos=t+j*n+h
                    s=M+pos
                    U=take(u,pos-h,h,L)
                    V=take(u,pos+n-h,h,L)
                    e=z[pos]-A*take(u,pos,n,L)
                    req=s*U+A*V
                    for c,b in [(c1,b1),(c2,b2)]:
                        delta,ts=divmod(t+b,n)
                        req+=c*take(u,ts+(j+delta)*n,h,L)
                        e-=c*take(u,pos,b,L)
                    assert abs(e)<=abs(c0)+pos+2+A+abs(c1)+abs(c2)
                    assert (W(U)-req-e)%(1<<h)==0
                    total+=1
    print('shifted identities',total,flush=True)

def band_cases(rng):
    total=0
    for h,D,L in product([2,5,8,11,18,51],[1,2,3,4],[1,4,8]):
        T=(L+1)*D*h
        for it in range(20):
            q=[rng.randrange(-4,6) for _ in range(D)]+[rng.choice((3,4,6,9))]
            M=sum(c<<(h*j) for j,c in enumerate(q))
            v=rng.choice([1,M,M+1,rng.randrange(1,M+2),(M+1)//2+1])
            z,u=path(M,v,T,rng)
            X=[take(u,i,h,T) for i in range(0,T,h)]
            for i in range(L*D):
                pos=(i+1)*h
                e=z[pos]-sum(q[j]*take(u,pos,h*j,T) for j in range(1,D+1))
                assert abs(e)<=sum(map(abs,q))+2+pos
                assert (W(X[i])-(q[0]+pos)*X[i]-sum(q[j]*X[i+j] for j in range(1,D+1))-e)%(1<<h)==0
                total+=1
    print('grouped identities',total,flush=True)

def count(M,n):
    # all starts and both allowed continuations at every ambiguous step
    def longest(s,x,a):
        h=0
        while h<6*n:
            y=x+x
            s+=1
            if y==s+1:
                return h+max([0]+[1+longest_bound(s,y-b*s,2*a+b,h+1)
                           for b in (0,1) if h<2 or (2*a+b)&7 not in (2,5)])
            b=int(y>s+1)
            a=(a*2+b)&7
            if h>=2 and a in (2,5):break
            h+=1
            x=y-b*s
        return h
    def longest_bound(s,x,a,h):
        if h>=6*n:return 0
        y=x+x
        return max([0]+[1+longest_bound(s+1,y-b*(s+1),a*2+b,h+1)
                        for b in (0,1) if 1<=y-b*(s+1)<=s+2 and
                        (h<2 or (a*2+b)&7 not in (2,5))])
    hist=Counter()
    for x in range(1,M+2):
        v=longest(M,x,0)
        if n<=7 or (v>=4*n and n<=12):
            last=max(k for k in range(6*n+1)
                     if any(allowed_word(u,k) for u in legal_walk(M,x,k)))
            assert v==last
        hist[v]+=1
    return [sum(v for k,v in hist.items() if k>=d*n) for d in range(1,7)],max(hist)

def run():
    rng=Random(177356032)
    sparse_cases(rng)
    band_cases(rng)
    print('n M number of starts with no isolated digit at lengths n through 6n; longest truncated at 6n')
    for n in [5,6,7,8,10,12,14,16,18]:
        for M in sorted({(1<<n)+(1<<(n//2)),(1<<n)-(1<<(n//2)),(1<<n)+(1<<isqrt(n*n//2))}):
            c,q=count(M,n)
            print(n,M,c,q,flush=True)
if __name__=='__main__':run()
