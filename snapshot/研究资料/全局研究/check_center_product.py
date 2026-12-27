"""Incoming and outgoing histories around a high multiple of two."""
from collections import Counter
from itertools import product
from random import Random

def W(b):
    return sum(i<<i for i in range(b.bit_length()) if (b>>i)&1)

def value(w):
    z=0
    for b in w:z=2*z+b
    return z

def table(k,l):
    m=1<<(k+l)
    left=Counter(W(a)%(1<<k) for a in range(1<<k))
    right=Counter(l*a-W(a) for a in range(1<<l))
    expected={(v*(1<<l)-u)%m:x*y for v,x in left.items() for u,y in right.items()}
    assert len(expected)==len(left)*len(right)
    assert sum(expected.values())==m
    direct=Counter((W(a)-l*a)%m for a in range(m))
    assert direct==expected
    return expected

def check(k,l,q,w,C):
    m=1<<(k+l)
    S=q*m
    E=value(w)
    B=lambda z:C.get((z-E)%m,0)
    counts=[0]*(S+l)
    for x in range(S-k):
        z=x
        for i,e in enumerate(w,S-k+1):
            z=(2*z+e)%i
        counts[z]+=1
    diff=0
    for z,f in enumerate(counts):
        d=B(z)-f
        assert d>=0
        diff+=d
    assert diff==k+sum(B(z) for z in range(l))
    rank=sum(t>0 for t in counts)
    assert q*len(C)-k-sum(B(z) for z in range(l))<=rank<=q*len(C)+l
    if not any(w):
        assert rank==q*len(C) and counts[0]==B(0)>=2
        x=S-k
        for i in range(x+1,S+l+1): x=(2*x)%i
        assert counts[x]>0
        # The formal last endpoint S+l+2 is replaced by zero.
        ideal=Counter()
        for r in range(q):
            for v in {W(a)%(1<<k) for a in range(1<<k)}:
                j=(r<<k)+v
                if j==0:j=S>>l
                for u in {l*a-W(a) for a in range(1<<l)}:
                    z=(j<<l)-u
                    if z==S-(2<<l)+l+2:z=0
                    assert z not in ideal and z<S+l
                    ideal[z]=C[((v<<l)-u)%m]
        assert all(a<=2*counts[z]<=2*a for z,a in ideal.items())
    return diff,rank

def main():
    rng=Random(120426)
    N=L=H=tests=0
    for h in range(2,12):
        for k in range(1,h):
            l=h-k
            C=table(k,l)
            N+=1<<h
            for q in (1,2,5):
                if h<=4:words=product(range(4),repeat=h)
                else:words=[(0,)*h,(1,)*h,(2,)*h,(3,)*h]+[
                    [rng.randrange(4) for _ in range(h)] for _ in range(17)]
                for w in words:
                    diff,r=check(k,l,q,w,C)
                    L+=q*(1<<h)-k
                    H+=diff>k
                    tests+=1
    print('formal words',N,'tables',tests,'actual starts',L,'deficit>k',H,flush=True)
    for k in (4,6,8,9,10):
        C=table(k,k)
        print('equal lengths',k,'product rank',len(C),'zero-input (deficit,rank)',
              check(k,k,1,[0]*(k*2),C),flush=True)
    print('OK')

if __name__=='__main__':main()
