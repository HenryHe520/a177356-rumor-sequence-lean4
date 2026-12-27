"""Independent checks for R32. Standard library only."""
from itertools import product
from fractions import Fraction

def price(c):
    z=0
    cost=0
    for x in reversed(c):
        z=0 if x else z+1
        cost+=1<<z
    return cost

def carries():
    n=7
    checks=0
    for c in product(range(4),repeat=n):
        a=sum(c)
        k=sum(bool(x) for x in c)
        p=price(c)
        for r in range(9):
            assert n*(1<<r)<=p+(1<<r)*(r+1)*(k+1)
        mass=sum(x<<j for j,x in enumerate(c))
        for q in (1,3,5,7,9):
            d0=d=-(q*mass)%2**n or 2**n
            for x in c:
                assert d>0 and not (d+q*x)%2
                d=(d+q*x)//2
            assert d>=1 and p+2*d<=q*a+2*d0
            checks+=1
    print('price and positive carries',checks)
    # Sparse marks with X=-1. Lengths 1,2,...; each block pays exactly its price.
    c=[]
    for r in range(1,31):
        c.extend([2**r-1]+[0]*(r-1))
    assert sum(x<<j for j,x in enumerate(c))==(1<<len(c))-1
    assert sum(c)==price(c)
    print('sharp sparse-mark example',len(c),'marks',30,'sum',sum(c))
    # Sparse marks with average tending to one. Exponential price wins.
    c=[]
    for r in range(1,31):c.extend([r]+[0]*(r-1))
    assert sum(c)==len(c)
    print('unit average example',len(c),'marks',30,'price',price(c))

def windows():
    tried=0
    for p in list(range(1,129))+[256,512,1024,2048]:
        H=3*p
        for m in range(p,3*p):
            N=1<<m
            l=m-p-5
            while l>=11 and 2**l>=H:
                L=1<<l
                d=2*m-l-2
                Q=1<<(m-l-5)
                a=(l+1)//2+4
                assert a<l and (L+H)*2**min(d,H)<N*N
                if d<=H:
                    # Worst B near 2N, not just the left end of the band.
                    assert (2*N+L+d)*(Q+1)<2**d
                    assert 2*(2*N+L+d)<2**(2*a)*Q
                    assert (L*L+2*L)*2**(H-d)<=N
                tried+=1
                if d>H:break
                l=a
    print('dyadic window inequalities',tried)

def real(t,limit):
    # Propagate the two coefficient columns by direct weighted residual counts.
    states={1:1}
    x=1
    u=t
    cells=[]
    start=t
    c=[]
    ratio=Fraction(0)
    prev=0
    checked=0
    for m in range(t+1,limit+1):
        x=2*x%m
        if x==0:break
        nxt={}
        for z,k in states.items():
            for y in (2*z,2*z-m):
                if 0<=y<=m+1:nxt[y]=nxt.get(y,0)+k
        states=nxt
        if x>2 or m==start+1:continue
        cells.append(m-start)
        start=m+1-x
        if x==2:continue
        c.append(len(cells)-1)
        n=len(c)
        A,B=states.get(0,0),states[1]
        assert B==2**(n-1)
        assert 2*A+c[0]==sum(v<<i for i,v in enumerate(c))
        if n>1:ratio=(ratio+c[-1])/2
        assert ratio==Fraction(A,B)
        assert sum(c[1:])==prev+2*ratio
        prev+=ratio
        assert m-u==sum(cells)-len(cells)+1
        for H in range(1,64):
            short=sum(h<=H for h in cells)
            assert c[-1]<=short+max((m-u)//H-1,0)
            checked+=1
        u=m
        cells=[]
    return c,checked

if __name__=='__main__':
    carries()
    windows()
    total=0
    for t in range(27,2049,4):
        if t%16 in (11,15):total+=real(t,16384)[1]
    for t in [75,127,207,1935,17243,250907]:
        c,k=real(t,1048576)
        total+=k
        print('real',t,'digits',c)
    print('real capacity checks',total)
    print('PASS zero windows, adjacent coefficients and real cells')
