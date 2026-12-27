"""Finite integer checks for the inequalities and arithmetic masks of round 35."""
from itertools import product
from math import prod

def phi(x):return max(1,2*x)
def price(w):return prod(max(1,x) for x in w)
def costs(w):
    p=1
    t=0
    for b in w:
        if b:t+=1
        else:p*=max(1,t);t=0
    return p*max(1,t)

def mask(M,h):
    def passes(r):
        A={r}
        for k in range(1,h+1):
            A={x//2 for a in A for x in (a,a+M-k) if x%2==0}
            if not A:return False
        return True
    return int(passes(1))+2*int(passes(M//2))

def m4(M):
    return int(M%16 in (0,12))+2*int(M%8==6 or M%16==8 or M%32==0)

def test():
    for M in range(0,65536,2):
        assert mask(M,4)==m4(M)
        assert (m4(M)==3)==(M%32==0)
        if m4(M)&2:assert not (m4(M+4)&2)
    print("four-step masks tested",32768)
    cases=0
    for n in range(11):
        for u in product((0,1,2),repeat=n):
            truth=[int(x!=0) for x in u]
            low=[int(x==2) for x in u]
            assert costs(truth)<=3**u.count(1)*costs(low)
            cases+=1
    print("erased label strings",cases)
    cases=0
    for a in range(128):
        for x in range(256):
            b,e=divmod(a+x,2)
            d=int(e==1 and a>0 and x<=1)
            assert 2**d*phi(b)<=phi(a)*max(1,x)
            cases+=1
    print("potential steps",cases)
    cases=0
    for k in (1,2,3,4):
        n=(8//k)*k
        for e0 in product((0,1),repeat=k):
            if not sum(e0):continue
            e=e0*(n//k)
            for c in product(range(3),repeat=n):
                a=sum((r-x)<<j for j,(r,x) in enumerate(zip(e,c)))%(1<<n)
                w=a
                b=0
                for j,(r,x) in enumerate(zip(e,c)):
                    if j%k==0:b+=c[j:j+k]!=e[j:j+k]
                    assert (w+x)%2==r
                    w=(w+x)//2
                    if j%k==k-1:
                        assert (1<<b)*phi(w)<=phi(a)*price(c[:j+1])**2
                        cases+=1
                s=''.join('U'+'V'*x for x in c)
                L=k+sum(e0)
                d=sum(x!=y for x,y in zip(s,s[L:]))
                assert d<=4*k*b
    print("block endpoints and shift checks",cases)
    print("PASS spike, run product, residue and period tests")

if __name__=='__main__':test()
