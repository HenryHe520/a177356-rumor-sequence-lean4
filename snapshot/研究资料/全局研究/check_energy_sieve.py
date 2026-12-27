"""Integer checks for the local energy and signed-word sieve."""
from itertools import product
from fractions import Fraction as F
from math import comb
from check_energy import advance, stats, diff


def signed(h):
    weights = [1<<i for i in range(h)]
    for w in product([-1,0,1], repeat=h):
        D = sum(x*y for x,y in zip(w,weights))
        W = sum(i*x*y for i,(x,y) in enumerate(zip(w,weights)))
        yield D,W,sum(abs(x) for x in w)


def check_uniqueness():
    for h in range(1,12):
        table = {(D,W) for D,W,r in signed(h)}
        assert len(table)==3**h
        for m in range(h+1):
            assert sum(1 for D,W,r in signed(h) if r==m)==comb(h,m)*2**m
    print('Unique (D,W) through h=11, layer 11 words', len(table))


def check_residues():
    count=0
    for h in range(1,7):
        for D,W,r in signed(h):
            e=sum((n*D-W-(n+1))%(1<<h)==0 for n in range(1<<h))
            assert e==(D%2==0)
            for j in range(1,5):
                B=1<<j
                for q in range(1,B):
                    good = 0
                    for n in range((1<<h)*B):
                        u=(B*(n*D-W)-q*n)%(B<<h)
                        if u<=q:
                            assert (u+q*n)%B==0
                            good+=1
                    assert good==q+(q&-q) and good<=B
                    count+=1
    print('Complete-period dyadic target counts',count)


def check_recursion():
    ct=paths=0
    for T in range(0,12):
        for cyclic in (False,True):
            a=[1]+[int(cyclic)]*(T+1)
            hist=[a]
            for n in range(T,66):
                m,e=stats(a,n)
                nxt=advance(a,n+1)
                if n:
                    b=F(e,n*(n+1))
                    eps=F(n*(m-a[0])-2*e,e)
                    assert F(stats(nxt,n+1)[1],2*(n+1)*(n+2))==b*(1+eps/(n+2))+F(a[0],(n+1)*(n+2))
                    for j in range(1,6):
                        d0=F(diff(a,n,j,n),n)
                        d1=F(diff(a,n,j,n+1),n+1)
                        r=1<<j
                        crossing=sum(a[d] for d in range(1,n+1) for q in range(1,r)
                                     if q*n<=d*r<=q*(n+1))
                        assert abs(d1-d0)<=F(2*r*m,n+1)+4*crossing
                        ct+=1
                if n>=T+5:
                    for h in [1,2,3,5]:
                        old=hist[-1-h]
                        b=[0]*(n+2)
                        for D,W,r in signed(h):
                            for d in range(n+2):
                                z=d-n*D+W
                                if not z%(1<<h):
                                    k=abs(z>>h)
                                    assert k<=n-h+1
                                    b[d]+=old[k]<<(h-r)
                                    paths+=1
                        assert a==b
                hist.append(nxt)
                a=nxt
    print('Saw angle bound tests and compatible weighted paths',ct,paths)


if __name__=='__main__':
    assert (22**22*78**78)**100*2**7700 > 100**10000
    check_residues()
    check_recursion()
    check_uniqueness()
