"""Determine full-state and output-measurable color moduli by exact arithmetic."""
from itertools import product
from math import gcd
from sympy import Matrix, Rational as F, eye, zeros, ones

def maximal(name,n,edges,dim):
    # edges are u,v,symbol,transition probability
    r=dim
    A=Matrix([[2,0],[2,2]])[:r,:r]
    e=eye(r)[:,0]
    M=[zeros(n),zeros(n)]
    for u,v,b,p in edges:
        assert p>0
        M[b][u,v]+=p
    P=M[0]+M[1]
    assert P*ones(n,1)==ones(n,1)
    assert all(y>0 for y in P**(n*n))
    # Find a path to every vertex and two consecutive closed walks.
    paths={0:zeros(r,1)}
    pot=paths.copy()
    prev=None
    for step in range(1,n*n+3):
        dst={}
        for u,v,b,p in edges:
            if u in paths:
                dst[v]=A*paths[u]+e*b
                pot.setdefault(v,(step,dst[v]))
        if 0 in dst and prev is not None and len(pot)==n:
            root=(A**(step-1)*(A-eye(r))).inv()*(prev-dst[0])
            break
        prev=dst.get(0)
        paths=dst
    else:raise ValueError('could not find consecutive closed walks')
    pot[0]=(0,zeros(r,1))
    C=[A**pot[v][0]*root+pot[v][1] for v in range(n)]
    g=0
    for u,v,b,p in edges:
        for x in C[v]-A*C[u]-e*b:
            a,d=map(int,x.as_numer_denom())
            assert d&(d-1)==0
            g=gcd(g,a)
    assert g
    while g%2==0:g//=2
    def reduce_entry(x):
        a,d=map(int,x.as_numer_denom())
        return (a*pow(d,-1,g))%g
    color=[tuple(map(reduce_entry,v)) for v in C]
    for u,v,b,_ in edges:
        assert all(t%g==0 for t in Matrix(color[v])-A*Matrix(color[u])-e*b)

    pi=(P.T-eye(n)).nullspace()
    assert len(pi)==1
    pi=pi[0]/sum(pi[0])
    basis=[ones(n,1)]
    for v in basis:
        for T in M:
            y=T*v
            if Matrix.hstack(*basis,y).rank()>len(basis):basis.append(y)
    basis=Matrix.hstack(*basis)
    vals={}
    for i,c in enumerate(color):
        vals[c]=vals.get(c,zeros(1,basis.cols))+pi[i]*basis[i,:]
    anchor=color[0]
    H=[]
    for a in vals:
        t=tuple((x-y)%g for x,y in zip(a,anchor))
        if all(vals.get(tuple((x+y)%g for x,y in zip(b,t)))==v for b,v in vals.items()):
            H.append(t)
    d=gcd(g,*(i for t in H for i in t))
    print(name,'dimension',r,'graph',g,'observable',d,'span',basis.cols,'|H|',len(H))
    print('colors',color)
    return g,d

def trial():
    vertices=list(product(range(3),repeat=2))
    for key,fun,target in [('iid',lambda k,l:F(1,2),(1,1)),
                    ('first',lambda k,l:F(k+1,4),(3,1)),
                    ('both',lambda k,l:F(3*k+l+1,10),(3,3))]:
        edges=[]
        for i,(k,l) in enumerate(vertices):
            p=fun(k,l)
            for b in range(2):
                v=vertices.index(((2*k+b)%3,(2*k+2*l)%3))
                edges.append((i,v,b,p if b else 1-p))
        for r in (1,2):assert maximal(key,9,edges,r)==(3,target[r-1])
    graph=[(0,0,1,0),(0,1,0,1),(1,2,0,0),(2,2,0,1),(2,3,1,0),(3,0,1,1)]
    for col in range(2):
        edges=[(u,v,bb[col],F(1,2) if u in (0,2) else F(1)) for u,v,*bb in graph]
        for r in (1,2):
            g,d=maximal('uv'[col],4,edges,r)
            if col==0:assert g==d==1
            if col==1 and r==2:assert g==d==3
if __name__=='__main__':trial()
