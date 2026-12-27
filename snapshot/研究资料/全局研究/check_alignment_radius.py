"""Three distances in the shifted-start table, exhaustive and physical checks."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from check_join_phase import hist, odd


def actual(t,j,h,g,y):
    a=t+j-h
    assert 2**(h+1)*(y+2**g)<=a
    n=0
    for u in range(1,a-g+1):
        x=u
        for s in range(a-g+1,a+1):
            x=2*x%s
        if x==y:continue
        for i in range(1,h+1):
            x=2*x%(a+i)
            if x==y<<i:
                n+=i==h
                break
    return n


def physical():
    hits=cases=0
    for T in (8192+6,8192+14,8192+28):
        for j in range(2,7):
            for h in range((j+1)//2,3*j//2+1):
                for g,y in ((0,1),(1,1),(1,2),(2,1)):
                    a=actual(T,j,h,g,y)
                    assert a==odd(T+j,h+g,y<<h)
                    cases+=1
                    hits+=a
                    if g==0:assert a==odd(T+j,h)
    print("real (T,j,h,g,y) cases",cases,"total first entries",hits)


def all_phases(H):
    depth=3*H//2
    left=isqrt(H-1)+1
    I=range(left,H+1)
    D=1<<depth
    # Independent calculation of maximum odd-history length, capped at depth.
    a=[[0]]+[hist(d) for d in range(1,depth+1)]
    M=[max([d for d in range(1,depth+1) if a[d][s%(1<<d)]]+[0]) for s in range(D)]
    flags=Counter()
    for t in range(D):
        early=late=next_ratio=Fraction(10)
        spots=[]
        b=[M[(t+j)%D] for j in I]
        for j,m in zip(I,b):
            x=bool(a[j][(t+j)%(1<<j)])
            assert x==(m>=j)
            if x:spots.append(j)
            for h in range((j+1)//2,3*j//2+1):
                ok=bool(a[h][(t+j)%(1<<h)])
                assert ok==(m>=h)
                if ok!=x:
                    if h>j:early=min(early,Fraction(h-j,j))
                    else:late=min(late,Fraction(j-h,j))
        for x,y in zip(spots,spots[1:]):next_ratio=min(next_ratio,Fraction(y,x))
        for den in (2,3,5):
            p=Fraction(1,den)
            up=not any(j<=m<j+j//den for j,m in zip(I,b))
            down=not any(j-j//den<=m<j for j,m in zip(I,b))
            space=not any(y*den<=x*(den+1) for x in spots for y in spots if x<y)
            assert (up,down,space)==(early>p,late>p,next_ratio>1+p)
            flags[den,up,down,space]+=1
    print("H",H,"residues",D,"triple checks",3*D)
    for den in (2,3,5):
        print("cut",den,"early late gap joint",
              *[sum(v for k,v in flags.items() if k[0]==den and k[i]) for i in (1,2,3)],
              flags[den,True,True,True])


if __name__=='__main__':
    physical()
    for H in (6,8,10):
        all_phases(H)
