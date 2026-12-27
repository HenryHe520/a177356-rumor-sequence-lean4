"""Finite tests for the planar selection, weights and entropy identities."""
from random import Random
from collections import defaultdict,Counter
from fractions import Fraction as F
from math import log2,pi,sin
from itertools import product

def densest(points,n):
    grid=defaultdict(list)
    for x,y in points:
        for j in range(n+1):
            grid[j,x>>j,y>>j].append((x,y))
    j,x,y=idx=max(grid,key=lambda v: F(len(grid[v])**4,1<<(3*v[0])))
    L=1<<j
    sel=set(grid[idx])
    assert len(sel)**4*2**(3*n)>=len(points)**4*L**3
    arr=[(i-x*L,k-y*L) for i,k in sel]
    for v in range(j+1):
        c=Counter((i>>v,k>>v) for i,k in arr)
        assert max(c.values())**4*L**3<=len(arr)**4*2**(3*v)
    return x*L,y*L,L,arr

def test_tubes(rnd):
    cases=hits=groups=0
    for n in range(4,9):
        S=1<<n
        for _ in range(45):
            points={(rnd.randrange(S),rnd.randrange(S)) for j in range(2*S)}
            bx,ay,L,arr=densest(points,n)
            W={rnd.randrange(S) for _ in range(S//4)}
            # t in [0,1), c rational, t can occur with different c's
            rows=[(rnd.randrange(S),rnd.randrange(S*S),rnd.randint(1,6)) for _ in range(35)]
            def ok(x,y,t,c):
                return ((t*(bx+x)+S*(ay+y)+c)//S)%S in W
            data=defaultdict(list)
            orig=0
            for t,c,w in rows:
                a=(-t*L)//S
                num=sum(ok(x,y,t,c) for x,y in arr)
                data[a].append((num,t,c,w))
                orig+=w*num
            selected=0
            for a,group in data.items():
                num,t,c,_=max(group)
                selected+=num*sum(u[3] for u in group)
                bvals=set()
                for x,y in arr:
                    if not ok(x,y,t,c):continue
                    hits+=1
                    b=(y*S+t*x)//S
                    assert a*S<=-t*L<(a+1)*S
                    assert b*S<=y*S+t*x<(b+1)*S
                    bvals.add(b)
                assert len(bvals)<=4*len({v%L for v in W})
                groups+=1
            assert selected>=orig
            cases+=1
    print('dyadic selections',cases,'slope groups',groups,'incidences',hits)

def kernels():
    tests=0
    for d in range(1,10):
        J=1<<d
        for t in range(-128,129):
            x=t/(256*J)
            y=(sin(pi*J*x)/(J*sin(pi*x)))**2 if t else 1
            assert (pi*pi/4)*y>=1-1e-12
            tests+=1
    print('kernel checks',tests)

def components():
    for m in range(1,21):
        p=(1+2**(-m))/2
        q=2**(-m-1)
        h=(-p*log2(p)-(2**m-1)*q*log2(q))/m
        assert .5<h<=.5+1/m
        if m in {2,4,8,16,20}:
            print('formal 0/fair half-mixture',m,round(h,9))
    for m in range(1,12):
        for theta in (F(1,8),F(1,3),F(1,2),F(9,10)):
            ps=(F(1,2), F(2,3), F(0))
            weights=(theta,(1-theta)/2,(1-theta)/2)
            x=y=z=0.
            for row in product(range(2),repeat=m):
                j=sum(row)
                ds=[float(p**j*(1-p)**(m-j)) for p in ps]
                mix=sum(float(w)*v for w,v in zip(weights,ds))
                x-=mix*log2(mix)
                for w,v in zip(weights,ds):
                    if v>0:
                        y-=float(w)*v*log2(v)
                        z+=float(w)*v*log2(v/mix)
            assert abs(x-y-z)<1e-9 and -1e-12<z<log2(3)
    print('component identities',44)

if __name__=='__main__':
    test_tubes(Random(208))
    kernels()
    components()
