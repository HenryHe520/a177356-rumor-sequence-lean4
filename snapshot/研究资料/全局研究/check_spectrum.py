"""Rational bounds for the two signed tests. Uses only already recorded events on the long orbit."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter


def extend(m,z,steps):
    yield z
    for k in range(m+1,m+steps):
        z = (2*z-1) % k + 1
        yield z


def bounds(m,z,steps=7,path=None):
    if path is None:
        path = list(extend(m,z,steps))
        assert 1 <= z <= m
    lo,hi = -F(1,m+steps-1), F(1,m+steps-1) # j+steps+2 = m+steps-1
    for t in range(m+steps-1,m-1,-1):
        j = t-3
        c = 2*path[t-m]-t-2
        D = (j+1)*(j+4)
        lo,hi = (c-t*hi)/D,(c-t*lo)/D
    return lo,hi


def classify(m,z,path=None):
    j = m-3
    lo,hi=bounds(m,z,path=path)
    c=2*z-m-2
    if j>=3:
        D=(j+1)*(j+4)
        assert -F(1,j+2)<lo<=hi<F(1,j+2)
        assert c-1<D*lo<=D*hi<c+1
    fail=[]
    for sign in (-1,1):
        L,U=(lo,hi) if sign>0 else (-hi,-lo)
        for d in (1,2):
            expected = m+2-sign*c <= 2*d
            threshold=F(1,j+2*d+2)
            assert not (L<=threshold<U)
            if (L>threshold)!=expected:
                fail.append((m,z,sign,d))
                assert j<7
    return fail


def paths(m,z,l=7):
    if l==1:
        yield [z]
        return
    for u in (2*z,2*z-m-1):
        if 1<=u<=m+2:
            for rest in paths(m+1,u,l-1):
                yield [z]+rest


def check_phase(m,z,steps=10):
    path = list(extend(m,z,steps+1))
    tail=[F(0)]
    for i in range(steps-1,-1,-1):
        k=m+i
        tail.append((2*path[i]-k-2-k*tail[-1])/((k-2)*(k+1)))
    ee=list(reversed(tail))
    # Choose the starting phase modulo two. No factorial needed.
    # X_{j+1}=(j+1)E_j+E_{j+1}. Begin at j+1.
    phase=(m-2)*ee[0]+ee[1]+(m-2)
    for i in range(1,steps):
        j=m-3+i
        x=(2*path[i-1]-(m+i-1)-2+ee[i])/(j+3)
        assert (phase-j-x)%2==0
        assert ((j+3)*phase-j+1)%2-1==ee[i]
        phase=(-(j+1)*phase)%2


def recorded():
    events=[]
    for f in ('canonical.log','canonical_continuation.tsv'):
        for line in Path(f).read_text(encoding='utf-8-sig').splitlines():
            t=line.split()
            if len(t)==3 and t[1] in ('U','V','Z'):
                events.append((int(t[0]),t[1]))
    assert len(events)==43 and events==sorted(set(events))
    same=True
    counts=Counter()
    for t,label in events:
        if label=='U':
            same=True
            m,z=t-1,1
        else:
            if label=='Z':
                same=not same
            m,z=t,(2 if same else t)
        assert not classify(m,z)
        lo,hi=bounds(m,z)
        code = ('-' if hi<0 else '+')+str(1+2*min(z,m+2-z))
        counts[code]+=1
        print(m,label,z,code)
    print('strict representative bands at recorded small events',dict(counts))


if __name__=='__main__':
    n=0
    fail=[]
    for m in range(3,151):
        for z in range(1,m+1):
            fail.extend(classify(m,z))
            if m<=45:
                check_phase(m,z)
            n+=1
    print('strict starts',n,'finite phase checks',sum(range(3,46)))
    print('low-layer failures of simplified tests',fail)
    examples=[(m,z,v) for m in range(3,10) for z in range(1,m+2) for v in paths(m,z)]
    bad={err for m,z,v in examples for err in classify(m,z,v)}
    print('small interior prefixes',len(examples),'possible failures',sorted(bad))
    recorded()
