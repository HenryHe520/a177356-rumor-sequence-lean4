"""Finite direct tests of window extension and moment inequalities."""
from collections import Counter
from math import log
from fractions import Fraction
from itertools import product

def conv(a,d,period=None):
    def at(j): return a[j%period] if period else a[j]
    return Counter({j:sum(at(j-i) for i in range(d)) for j in
                    (range(period) if period else range(min(a),max(a)+d))})

def expand(a,n,period=None):
    b=Counter()
    for k,v in a.items():
        for y in (2*k,2*k+n):
            b[y%(2*period) if period else y]+=v
    return b

def check_windows():
    cnt=moment=0
    for j in range(1,6):
        for a in product(range(3),repeat=j):
            z=Counter(dict(enumerate(a)))
            for d in range(1,9):
                for p in (None,j):
                    w=conv(z,d,p)
                    big=conv(z,d+1,p)
                    for q in (1,2,3,4,5):
                        assert d*sum(x**q for x in big.values())<=(d+2**q-1)*sum(x**q for x in w.values())
                        moment+=1
                    new=conv(expand(z,d+1,p),d+1,None if p is None else 2*p)
                    ext=Counter({2*k+i:v for k,v in big.items() for i in range(2)})
                    assert new==ext
                    cnt+=1
    print('arbitrary words: sliding identities',cnt,'moment bounds',moment)

def check_h1():
    ntests=general=0
    for t in range(17):
        for periodic in (False,True):
            z=Counter({0:1})
            for h in range(1,14):
                n=t+h
                z=expand(z,n,2**(h-1) if periodic else None)
                w=conv(z,n,2**h if periodic else None)
                assert sum(w.values())==n*2**h
                lhs=Fraction(sum(x*x for x in z.values()),2**h)
                rhs=Fraction((n+1)*(n+2)*(t if periodic else 1),(t+1)*(t+2)) if t else Fraction((n+1)*(n+2),6)
                assert lhs<=rhs
                e=sum(x*log(x) for x in z.values())/2**h
                target=(log(t) if periodic and t else 0)+2*log(2)*sum(1/j for j in range(max(1,t)+1,n+1))
                assert e<=target+1e-11
                assert len(z)/2**h+1e-12>=(max(t,1)/n)**(2*log(2))/(max(t,1) if periodic else 1)
                ntests+=1
                for q in (1,2,3,4,5):
                    v=Fraction(max(t,1)**(q if periodic else 1),n)
                    for m in range(max(1,t),n):
                        v*=Fraction(m+2**q-1,m)
                    assert Fraction(sum(x**q for x in z.values()),2**h)<=v
                    general+=1
    print('weighted cases',ntests,'exact integer-moment checks',general)
    print('entropy and image bounds checked with floating tolerance 1e-11 and 1e-12')
if __name__=='__main__':
    check_windows()
    check_h1()
