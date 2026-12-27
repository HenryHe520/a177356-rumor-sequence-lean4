"""Finite consistency checks for the longer-history sieve and packing."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import cos, pi, factorial
from numpy import bincount, arange, minimum, fft, max as array_max, abs as array_abs
from check_grouped_law import W, F


def check_absolute():
    # Rational upper bounds using gamma^2 < (2+14143/10000)/4.
    gamma2=Fraction(34143,40000)
    assert gamma2**9 < Fraction(1,4)
    # 2^-0.228 > gamma^2, so alpha > .114.
    assert gamma2**250 * 2**57 < 1
    # exp(1) < 2.718282 from series with ratio <1/13 after term 12.
    upper=sum(Fraction(1,factorial(i)) for i in range(12))+Fraction(13,12*factorial(12))
    assert upper < Fraction(2718282,10**6)
    invlower=sum(Fraction(1,10**i*factorial(i)) for i in range(8))
    assert 10*(1-1/invlower)>Fraction(95162,100000)
    # e^.1 upper via geometric tail.
    invupper=invlower+Fraction(90,89*10**8*factorial(8))
    assert 10*(1-1/invupper)<Fraction(95163,100000)
    for L in [1,3]:
        p=Fraction(1,1+4*L)
        c=Fraction(1,10)
        loss=L*c*p**4/(2*p*p+c*(2*upper**(4*L)-1))
        assert loss>(Fraction(1467,10**8) if L==1 else Fraction(322,10**12))
        print('guaranteed loss and rate upper estimate',L,float(loss),float(L*p-loss))


def frequency():
    # Direct transform for every u, frequency and r in small ranges.
    count=0
    ratios=[0,0]
    gamma=cos(pi/8)
    for ell,b in [(8,1),(9,2),(11,2),(12,3),(13,1),(14,3),(15,2)]:
        h=ell+b
        Q=1<<h
        for u in range(1,1<<b,2):
            for r in [0,1,2,17]:
                m=[((W(x)-r)*pow(x,-1,Q))%Q for x in range(u,1<<ell,1<<b)]
                a=array_abs(fft.rfft(bincount(m,minlength=Q)))/len(m)
                for i in range(h):
                    t=slice(1<<i,None,2<<i)
                    mx=array_max(a[t])
                    bound=gamma**max(0,(ell-b)//2-i-2)
                    assert mx<=bound+1e-12
                    ratios[(h-i)%2]=max(ratios[(h-i)%2],float(mx/bound))
                    count+=len(a[t])
    print('Fourier magnitudes by conjugate pairs',count,'largest ratios by parity',ratios)


def ap_groups():
    # First construct all long odd words. Independently reconstruct each
    # group using a short arithmetic progression with correlated step.
    count=0
    for ell in range(3,12):
        for b in range(1,min(ell,6)+1):
            L=1<<ell
            B=1<<b
            T=range(11,11+B//2+1)
            for r in [0,1]:
                direct=Counter()
                for w in range(1,L*B,2):
                    m=(W(w)-r)*pow(w,-1,L*B)%(L*B)
                    direct[m%L,w%L,m//L]+=1
                groups=defaultdict(list)
                p=[Counter(F(s,x)%B for x in range(B)) for s in range(B)]
                for x in range(1,L,2):
                    s0=(W(x)-r)*pow(x,-1,L)%L
                    groups[s0].append(x)
                    v=-(F(s0,x)+r)//L
                    for t in T:
                        expected=p[(s0-ell)%B][(v-t*x)%B]
                        assert direct[s0,x,t%B]==expected
                        if r==1:
                            assert expected==direct[s0,L-x,t%B]
                        count+=1
                for s0,xs in groups.items():
                    qsum=sum(any(direct[s0,x,t%B] for x in xs) for t in T)
                    singles=sum(direct[s0,x,t%B]>0 for x in xs for t in T)
                    assert qsum*(1<<r)<=singles
    print('progression and sign pairing checks',count)


def greedy():
    # Compare both greedy selections to the intersection of all maximum sets.
    cases=0
    for d in [1,2,3,4,7]:
        n=11
        best=[0]*(1<<n)
        must=[0]*(1<<n)
        for mask in range(1,1<<n):
            i=mask&-mask
            no=mask^i
            yes=mask&~(i*((1<<d)-1))
            a,b=best[no],1+best[yes]
            left,right=must[no],must[yes]|i
            best[mask]=max(a,b)
            must[mask]=left if a>b else right if b>a else left&right
            selections=[]
            for order in [range(n),reversed(range(n))]:
                selected=0
                for k in order:
                    if (mask>>k)&1 and not any((selected>>j)&1 for j in range(max(0,k-d+1),min(n,k+d))):
                        selected|=1<<k
                assert selected.bit_count()==best[mask]
                selections.append(selected)
            assert selections[0]&selections[1]==must[mask]
            cases+=1
    print('packing configurations',cases)


if __name__=='__main__':
    check_absolute()
    frequency()
    ap_groups()
    greedy()
