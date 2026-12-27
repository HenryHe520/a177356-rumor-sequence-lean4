"""Check inner paths, unequal terminal times and the arithmetic alignments over short intervals."""
from fractions import Fraction as F
from random import Random
from collections import Counter
from pathlib import Path

B=2
SLOPES=((0,1),(1,1),(1,3),(2,3))
rho={F(0):F(0),F(1):F(2),F(1,3):F(8,9),F(2,3):F(10,9)}

def paths(n,h):
    for i in range(h+1):
        s=n+i
        for p,q in SLOPES:
            for z in range(max(1,(s*p-B+q-1)//q),min(s+1,(s*p+B)//q)+1):
                stack=[(z,)]
                for r in range(s,n,-1):
                    stack=[((w[0]+r*b)//2,)+w for w in stack for b in (0,1)
                           if not (w[0]+r*b)%2 and 2<=w[0]+r*b<=2*r]
                for w in stack:
                    yield w,p,q,q*z-p*s

def suffix(t,w):
    l=len(w)-1
    X=0
    for i in range(1,l+1):
        b,a=divmod(2*w[i-1]-w[i],t+i)
        assert not a and b in (0,1)
        X=2*X+b
    G=sum((t+l-j)<<j for j in range(l) if (X>>j)&1)
    assert G+w[l]==w[0]<<l and 0<=G-t*X<2<<l
    return X,G-t*X

def check(n,H,c):
    h=5*H//2
    L=H-6
    t=n+L
    seen={}
    bad=False
    for y,p,q,I in paths(n,h):
        j=len(y)-1
        c['histories']+=1
        for sign in (1,-1):
            for d in range(1,B+1):
                for x,a,b,J in seen.get((y[0]-sign*d)%n,()):
                    i=len(x)-1
                    c['pairs']+=1
                    if j>7:
                        bad=True
                        c['later']+=1
                    D=d
                    prev=0
                    for l in range(min(i,L)+1):
                        e,r=divmod(D-sign*(y[l]-x[l]),n+l)
                        assert not r and prev<=e<=1 and d<<l<=D<=(d+2)<<l
                        prev=e
                        if l<min(i,L): D=2*D+2*e
                    if i>=L:
                        c['late aligned']+=1
                        m,g=j-L,j-i
                        U,A=suffix(t,y[L:])
                        V,C=suffix(t,x[L:])
                        E=sign*(D<<m)-F(p*m+I,q)+(1<<g)*F(a*(m-g)+J,b)
                        assert (U-(V<<g)+sign*(e<<m)+F(p,q)-(1<<g)*F(a,b))*t-E==(C<<g)-A
                        mod=1<<min(H-2,m)
                        assert not (q*(t*U+A)+p*(t+m)+I)%mod
                        assert not ((b*(t*V+C)+a*(t+m-g)+J)<<g)%mod
                    else:
                        slope=F(a,b)-sign*e
                        R=F(J,b)+sign*D-rho[slope]
                        assert R!=0
                        for l in range(i,min(j,L)+1):
                            assert y[l]==slope*(n+l)+rho[slope]+R
                            R*=2
                            slope=2*slope-int(slope>=F(1,2))
                        if j<L:
                            assert j<=10
                            if q==b==1: assert j<=7
                            c['early']+=1
                        else:
                            c['mixed']+=1
                            suffix(t,y[L:])
        seen.setdefault(y[0]%n,[]).append((y,p,q,I))
    c['exceptional j>7']+=bad

def main():
    rnd=Random(20261226)
    total=Counter()
    for H in (9,10,12,14,16,18,20,24,28,34,42):
        c=Counter()
        ns=rnd.sample(range(1<<H,2<<H),256)
        for n in ns:
            if Path('pause_replay.flag').exists():return
            check(n,H,c)
        c['layers']=len(ns)
        total.update(c)
        print(H,dict(c),flush=True)
    print('total',dict(total),flush=True)

if __name__=='__main__': main()
