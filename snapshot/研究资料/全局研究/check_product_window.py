"""Fejer domination and product counts in the lower window."""
from math import cos,pi,prod
from collections import Counter
from random import Random
rng=Random(2842)

cases=terms=grids=0
for l in range(2,25):
    for d in sorted({0,l//8,l//4}):
        H=l+d
        b=H//2
        a=H-b
        R=1<<(l-a)
        m=1<<b
        assert R*(1<<d)==m
        for j in range(2 if l>=17 else 5):
            cutoff=1<<(d+rng.randrange(4))
            start=rng.randrange(-R*2,R*2)
            center=start+R//2
            S=rng.randrange(1<<a)+center*(1<<a)
            V=[i for i in range(1,b) if rng.randrange(2)]
            def Q(u,k):
                return prod(cos(pi*((k*(S-i)+(k*u<<a))%(1<<(H-i)))/(1<<(H-i)))**2
                            for i in V)
            f=[prod(cos(pi*((w<<i)%m)/m)**2 for i in V) for w in range(m)]
            assert abs(sum(f)/m-2**(-len(V)))<1e-9
            actual=fejer=total=0
            counts=Counter()
            for k in range(1,cutoff+1):
                for u in range(1-2*R,2*R):
                    v=Q(u,k)
                    if start-center<=u<start+R-center:actual+=v
                    w=1-abs(u)/(2*R)
                    fejer+=v*w
                    total+=f[k*u%m]*w
                    if u:counts[k*u%m]+=1
                    terms+=1
            assert actual<=2*fejer+1e-7
            assert fejer<=total+1e-7
            assert total<=cutoff+max(counts.values())*sum(f)+1e-7
            cases+=1
            grids+=m
print('windows',cases,'weighted terms',terms,'grid terms',grids,'ok')
