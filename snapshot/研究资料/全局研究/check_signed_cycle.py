"""Independent integer checks for signed cycles and repeated slopes."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random
import networkx as nx

stats=Counter()
rng=Random(177356)

def cycles():
    w=(1,0,-1,-1,0,1)
    rotations={w[k:]+w[:k] for k in range(6)}
    expected=set()
    for word in rotations:
        p=sum(x<<(5-j) for j,x in enumerate(word))
        assert p%21==0
        p//=21
        b=sum((j+1)*x*(1<<(5-j)) for j,x in enumerate(word))
        assert (3*b+6*p)%63==0
        c=(3*b+6*p)//63
        expected.add((p,c))
    for q in range(1,181):
        # Only generate states which allow some starting phase.
        G=nx.DiGraph()
        for e in range(-q,q+1):
            g=gcd(e,q)
            if q%2==0 and e%2==0:
                # Work with reduced denominator on cycles.
                continue
            if g!=1:
                continue
            for y in range(-2*q,2*q+1):
                for a in (-1,0,1):
                    ep=2*e-q*a
                    yp=2*y-2*e
                    if abs(ep)<=q and abs(yp)<=2*q and gcd(ep,q)==1:
                        G.add_edge((e,y),(ep,yp),letter=a)
        stats["vertices"]+=len(G)
        stats["edges"]+=G.size()
        recurrent=set()
        for C in nx.strongly_connected_components(G):
            u=next(iter(C))
            if len(C)==1 and not G.has_edge(u,u):
                continue
            recurrent|=C
            if q>1:
                assert q==3 and len(C)==6 and G.subgraph(C).size()==6
                t=u
                word=[]
                for _ in range(6):
                    v,=[x for x in G[t] if x in C]
                    word.append(G[t][v]["letter"])
                    t=v
                assert t==u and tuple(word) in rotations
        want={(0,0),(1,2),(-1,-2)} if q==1 else expected if q==3 else set()
        assert recurrent==want, (q,recurrent,want)
        stats["cycle states"]+=len(recurrent)
        stats["denominators"]+=1

def periodic():
    for h in range(1,12):
        q=(1<<h)-1
        w0=(1,0,-1,-1,0,1)
        for w in product((-1,0,1),repeat=h):
            p=sum(x<<(h-1-j) for j,x in enumerate(w))
            v=sum((j+1)*x*(1<<(h-1-j)) for j,x in enumerate(w))
            stats["period words"]+=1
            if (q*v+h*p)%(gcd(p,q)*q):
                continue
            stats["admitted"]+=1
            assert len(set(w))==1 or (h%6==0 and any(w==tuple(w0[(i+j)%6] for i in range(h)) for j in range(6)))

def tracking():
    for t in range(30,400,3):
        paths=[]
        for _ in range(35):
            a,b=rng.sample(range(1,t+1),2)
            path=[]
            for k in range(t+1,t+120):
                if a==b:break
                x=int(2*a>k)
                y=int(2*b>k)
                path.append((a-b,x-y))
                a,b=2*a-x*k,2*b-y*k
            paths.append(path)
        for path in paths:
            seen={}
            L=6
            for k in range(len(path)-L):
                key=tuple(a[1] for a in path[k:k+L])
                if key in seen:
                    l=seen[key]
                    p=path[k][0]-path[l][0]
                    q=k-l
                    g=gcd(q,p)
                    p//=g; q//=g
                    s=t+l
                    e=p
                    y=q*path[l][0]-s*p
                    z=w=0
                    for j,u in enumerate(key,1):
                        e,y=2*e-q*u,2*y-2*e
                        z,w=2*z+u,2*w+j*u
                        assert (k-l)*e==q*(path[k+j][0]-path[l+j][0])
                        assert y==q*path[l+j][0]-(s+j)*e
                        assert (1<<j)*(q*path[l][0]-s*p)==y+q*w+j*e
                        stats["signed tracking"]+=1
                seen[key]=k
    assert 12**12<2**5*11**11

if __name__=="__main__":
    periodic()
    tracking()
    cycles()
    print(sorted(stats.items()))
    print("all integer checks passed")
