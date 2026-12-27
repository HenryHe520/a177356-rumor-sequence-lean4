"""Finite signed expansions. Exact first block with no interior restrictions."""
from check_signed_power import possibly
from collections import Counter
from itertools import product

def upper_values(h,a,r):
    # z=n-r, r>=-1. Any finite expansion satisfies abs(d_i)<=i+1.
    N=1<<h
    w=h+a
    n=N+a
    for D in range(max(1,r-4),r+5):
        if abs((a-r+D)*(N+a)-a*(n-r))>=4*(N+a):
            continue
        # Weighted value of the complementary word with digits 0,1,2.
        width=(D-1).bit_length()
        for bits in product(range(3),repeat=width):
            if sum(v<<j for j,v in enumerate(bits))!=D-1:
                continue
            W=sum((j*v)<<j for j,v in enumerate(bits))
            t=(D-r-2)*N+w*D+2-W
            if abs(t)<=n+h+1:
                yield t

def low_values(h,a,r):
    N=1<<h
    w=h+a
    n=N+a
    for y in range(max(0,r-4),r+5):
        if abs((r-y)*n-a*r)>=4*n:continue
        l=y.bit_length()
        for digit in product((-1,0,1),repeat=l):
            u=sum(t<<j for j,t in enumerate(digit))
            if u!=y and u!=y-(1<<l):continue
            F=sum(((w-j)*t)<<j for j,t in enumerate(digit))
            if u==y:
                t=N*(r-y)-F
                if abs(t)<=n+h+1:yield t
            else:
                base=N*(r-y)-F-((w-l+2)<<l)
                for i in range(l+1,h+1):
                    t=base+(1<<i)
                    if abs(t)<=n+h+1:yield t

def direct(h,a,z):
    n=(1<<h)+a
    S={z}
    for j in range(1,h+1):
        p=n+j
        S={2*v-t*p for v in S for t in (-1,0,1) if abs(2*v-t*p)<=p+1}
    return S

def verify():
    checks=Counter()
    for h in range(6,14):
        for a in range(-3,4):
            n=(1<<h)+a
            for r in range(-1,9):
                assert direct(h,a,n-r)==set(upper_values(h,a,r))
                checks["upper"]+=1
                if r>=1:
                    assert direct(h,a,r)==set(low_values(h,a,r))
                    checks["lower"]+=1
    print("tables",dict(checks),flush=True)

def candidates(h,a,r,upper,c=None):
    if c is None:c=h-3*(h-1).bit_length()-20
    foo=upper_values if upper else low_values
    return [t for t in foo(h,a,r) if possibly(h,a,c,abs(t))]

def band(h,lo,hi):
    c=h-3*(h-1).bit_length()-20
    t=2*h+c
    count=0
    assert 0<=c and -h<lo<hi<2*h
    for a in range(lo,hi+1):
        tail=list(upper_values(h,a,0))
        assert tail
        count+=len(tail)
        assert not candidates(h,a,0,True)
    print("forced prefix",h,lo,hi,"steps",t,"latest offset",lo+t,
          "positions",hi-lo+1,"states",count,flush=True)

def near(h,rad):
    assert h>rad+10
    c=h-3*(h-1).bit_length()-20
    exceptions=[]
    for u in range(-rad,rad+1):
        a=u-1
        if u<=0 and candidates(h,a,-u-1,True):exceptions.append((u,"skip"))
        if u!=-1 and candidates(h,a,abs(u+1),False):exceptions.append((u,"take"))
    print("block H",h,"radius",rad,"span",3*h+c-1,"unresolved",exceptions,flush=True)

if __name__=='__main__':
    verify()
    band(1000,-357,32)
    band(1536,-112,693)
    band(9999,-2376,2132)
    near(777,3)
    near(1536,3)
    near(1777,3)
