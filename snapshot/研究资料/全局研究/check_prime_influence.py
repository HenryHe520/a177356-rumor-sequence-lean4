"""Compare exact first-coordinate influences and the zero-gap criterion."""
from fractions import Fraction as Fr
from itertools import combinations, product, groupby
from math import prod
from collections import Counter,defaultdict

def ordinary(x,p,m):
    for j in range(p+1,m+1):
        x=2*x%j
    return x

def compare(ps,m):
    p0,*tail=ps
    states={}
    D=prod(ps)
    for a in product(*(range(p) for p in ps)):
        z=0
        for j in range(1,m+1):
            z=(2*z+(a[ps.index(j)] if j in ps else 0))%j
        states[a]=int(z!=0)
    lower=Fr(p0-1,p0*ps[-1])
    bit=bool(any(states.values()))
    mind=[]
    for p,q in zip(ps,ps[1:]):
        g=[2*ordinary(x,p,q-1)%q for x in range(p)]
        R=len(set(g))
        s=min(sum(g[x]!=g[(x+d)%p] for x in range(p)) for d in range(1,p))
        bit=bit and R>=2
        if R>=2:
            assert s>=R
            if p>=4*(1<<(q-p-1)): assert 2*s>=p
        lower*=Fr(s,p)
        mind.append(s)
    counts=Counter(a[1:] for a,v in states.items() if v)
    E=Fr(sum(x*(p0-x) for x in counts.values()),D*p0)
    assert (E!=0)==bit
    if bit: assert E>=lower
    # Real rational Fourier coefficients all have the same zero status for
    # primitive vectors. Compute the squared sum by conditional variance only.
    return int(bit),E,lower,mind

if __name__=='__main__':
    ns=hits=0
    for r in (1,2,3):
        for ps in combinations([3,5,7,11,13,17,19],r):
            for m in [ps[-1],ps[-1]+1,2*ps[-1],4*ps[-1]]:
                s,*_=compare(ps,m)
                ns+=1
                hits+=s
    print('tests',ns,'positive',hits,'zero',ns-hits)
    for ps,m in [((3,5,7),7),((3,5,7),8),((3,5,7),14),
                 ((3,5,7),24),((3,11,13),14),((5,7,11,13),16)]:
        ok,E,A,d=compare(ps,m)
        print(ps,'to',m,'positive',ok,'energy',E,'bound if positive',A,
              'minimum change counts',d)
