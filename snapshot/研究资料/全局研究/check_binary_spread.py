"""Exact small instances and period certificate for the inverse support estimate."""
from fractions import Fraction
from collections import Counter
from itertools import combinations_with_replacement
from random import Random
from math import prod

rng=Random(231211)
totals=Counter()

def valuation(v):
    assert v
    return (v&-v).bit_length()-1

def leading(a):
    """Order for the signed coefficient vector in Z[x]/(x^p+1).
    Return the full order, the order reduced mod p, and the size of support."""
    p=len(a)
    if not any(a):return None
    d=min(valuation(abs(v)) for v in a if v)
    z=0
    for i,v in enumerate(a):
        if (v>>d)&1:
            # (1+T)^i has exactly the submasks of i as exponents modulo 2.
            b=i
            while b:
                z^=1<<b
                b=(b-1)&i
            z^=1
    r=valuation(z)
    support=sum(x!=0 for x in a)
    assert r<p and 1<<r.bit_count()<=support
    return d*p+r,r,support

def low_counts(x,p):
    a=[0]*p
    for v in x:a[v%p]+=1
    return a

def signed(x,p):
    a=low_counts(x,2*p)
    return [a[i]-a[i+p] for i in range(p)]

def balanced(x,p):
    mask=0
    for k in range(p.bit_length()-1):
        c=low_counts(x,2<<k)
        if c[:1<<k]==c[1<<k:]:
            mask|=1<<k
    return mask

def check_mask(x,p):
    v=leading(signed(x,p))
    if v is None:return
    mask=balanced(x,p)
    assert 1<<(mask|v[1]).bit_count()<=len(x), (x,p,v,mask)
    totals['mask checks']+=1

def mul(a,b):
    p=len(a)
    c=[0]*p
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[(i+j)%p]+=x*y*(-1 if i+j>=p else 1)
    return c

def random_rings():
    for p in [1,2,4,8,16,32,64]:
        for _ in range(500):
            a=[rng.randrange(-7,8) for _ in range(p)]
            b=[rng.randrange(-7,8) for _ in range(p)]
            if not any(a) or not any(b):continue
            assert leading(mul(a,b))[0]==leading(a)[0]+leading(b)[0]
            totals['signed products']+=1
        for _ in range(800):
            x=[rng.randrange(p*2) for _ in range(rng.randrange(1,4*p+1))]
            check_mask(x,p)
    for p,maxm in ((2,13),(4,9),(8,6)):
        for m in range(1,maxm+1):
            for x in combinations_with_replacement(range(2*p),m):
                check_mask(x,p)

def actual():
    for k in range(1,11):
        n=1<<k
        for _ in range(1100):
            s=rng.randrange(k,k+3*n)
            t=rng.randrange(1,10)
            x=[rng.randrange(n) for _ in range(t)]
            if rng.randrange(2):
                i=rng.randrange(k)
                x+=[(z+(1<<i))%n for z in x]
            m=len(x)
            y=low_counts(x,n)
            W=[]
            for i in range(k):
                w=(s-i)<<i
                W.append(w)
                y=[z+y[(j-w)%n] for j,z in enumerate(y)]
                p=1<<i
                co=[0]*(2*p)
                for j,z in enumerate(y):co[j%(2*p)]+=z
                if min(co)==max(co):continue
                a=leading(signed(x,p))
                b=leading([x-y for x,y in zip(co[:p],co[p:])])
                assert a and b
                exps=set(valuation(w) for w in W)
                assert i not in exps
                missing=sum(1<<j for j in range(i) if j not in exps)
                assert missing&~balanced(x,p)==0
                assert 1<<(a[1]|missing).bit_count()<=m
                assert b[0]==a[0]+sum(min(w&-w,p) for w in W)
                assert all(co[j]+co[j+p]==2*m for j in range(p))
                deficit=sum(max(m-r,0) for r in co)
                assert deficit>=b[2]>=1<<b[1].bit_count()
                totals['first discrepancies']+=1
                break

def pattern(P):
    a=[j+valuation(P-j) for j in range(1,P)]
    assert max(a)<P
    B=sum(1<<i for i in set(a))
    A=sum(1<<i for i in a)
    T=2*((1<<P)-1)-A
    assert 0<=T<1<<P
    return B,T

def cost(P,B,T):
    # Scale weights by 4. Addition r+T gives q.
    C=[0,0]
    for i in range(P):
        N=[10*P+1]*2
        for carry in (0,1):
            for y in (0,1):
                v=carry+((T>>i)&1)+y
                z=C[carry]+4*((B>>i)&1)*(v&1)+3*y
                N[v>>1]=min(N[v>>1],z)
        C=N
    return min(C)

def period(P):
    B,T=pattern(P)
    d=P-B.bit_count()
    D=cost(P,B,T)
    if P<=16:
        c=min(4*(((T+r+b)%(1<<P))&B).bit_count()+3*r.bit_count()
              for r in range(1<<P) for b in (0,1))
        assert c==D
    if P<64:return
    alpha=Fraction(d-1,P)
    beta=Fraction(D-4,4*P)
    gamma=Fraction(3,4)
    slope=(1-(alpha+beta)/gamma)/alpha
    assert slope>1
    power=slope+1/gamma
    print('period',P,'missing',d,'cost4',D,'alpha',alpha,'beta',beta,
          'sum power',power,'final',1/(power+1),flush=True)
    if P==4096:
        assert (d,D)==(1398,2495)
        assert 1/(power+1)==Fraction(4191,13988)

def shifted_blocks():
    # Independent complete-width oracle for the cost of -sum(2^valuation)
    # measured with the true mask rather than a periodic submask.
    for P in (8,16,32,64,128,256):
        B,T=pattern(P)
        c=cost(P,B,T)
        d=P-B.bit_count()
        for _ in range(300):
            k=rng.randrange(P,5*P)
            s=rng.randrange(k,k+10*P)
            j0=s%P
            L=(k-j0)//P
            if not L:continue
            idx=[j+valuation(s-j) for j in range(k)]
            mask=sum(1<<i for i in set(idx) if i<k)
            S=sum(1<<i for i in idx if i<k)
            assert k-mask.bit_count()>=(d-1)*L-2*P
            # cost() allows both incoming carries, which may cost one extra.
            assert cost(k,mask,(-S)%(1<<k)) >= (c-4)*L-8*P-12
            totals['shifted blocks']+=1

if __name__=='__main__':
    random_rings()
    actual()
    for a in range(2,13):period(1<<a)
    shifted_blocks()
    for k,n in totals.items():print(k,n)
    print('PASS')
