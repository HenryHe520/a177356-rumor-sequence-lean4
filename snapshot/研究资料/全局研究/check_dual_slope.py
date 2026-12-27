"""Exact congruence checks, with all binary inputs at low depths."""
from collections import Counter,defaultdict
from math import gcd

def val(x):return (x&-x).bit_length()-1

def delay(a,b,d):
    assert d%2==0
    eps=1 if ((1+d)*b-a)%4==0 else -1
    x=eps*b-a
    y=-eps*b*(d//2)
    assert x or y
    ell=0
    while not (x-2*y)%4:
        assert x%2==0 and (y-x//2)%2==0
        x//=2
        y=(y-x)//2
        ell+=1
    D=(x-2*y)*a%4
    assert ell>=1 and 0<D<=3
    if eps*b!=a:
        s=val(eps*b-a)
        assert (D!=2)==((d-(s<<s))%(2<<s)==0)
        assert (D!=2)==(s==ell)
    else:assert D==2
    return ell,D,eps

def lowtests(a,b,d,N):
    l,D,eps=delay(a,b,d)
    Q=1<<N
    deriv=[sum(i*(x>>i&1)*(1<<i) for i in range(N)) for x in range(Q)]
    count=branches=0
    # For v fixed, the equation in the first coordinate fixes u modulo Q.
    inv=pow(a,-1,Q)
    for c in range(0,Q,7):
        groups=defaultdict(list)
        for v in range(Q):
            u=((c+eps*b*v)*inv)%Q
            x=a*u-eps*b*v
            w=a*deriv[u]-eps*b*(deriv[v]-d*v)
            key=((w-N*(x-c))%(2*Q))
            groups[key].append((u,v))
        for g in groups.values():
            for j,(u,v) in enumerate(g):
                for U,V in g[:j]:
                    i=val(v-V)
                    assert val(u-U)==i
                    assert ((u^v)|(U^V))&(1<<i)==0
                    count+=1
                    if i+l<N:
                        k=i+l
                        m=(u>>k&1)-(v>>k&1)
                        M=(U>>k&1)-(V>>k&1)
                        assert (m-M-D*((v>>i&1)-(V>>i&1)))%4==0
                        assert (m*M!=0)==(D==2)
                        branches+=1
            if D==2:
                assert len(g)**2<=1<<(N+l)
    return count,branches

if __name__=="__main__":
    classes=Counter()
    for a in range(1,256,2):
        for b in range(1,256,2):
            if gcd(a,b)>1:continue
            for d in range(0,31,2):
                if a==b and d==0:continue
                l,D,e=delay(a,b,d)
                classes[D]+=1
    print("residue totals",sorted(classes.items()))
    n=k=0
    for a in range(1,16,2):
        for b in range(1,16,2):
            if gcd(a,b)>1:continue
            for d in (0,2,4,6,8):
                if a==b and d==0:continue
                c,j=lowtests(a,b,d,7)
                n+=c
                k+=j
    print("first differences",n,"delayed digits",k)
