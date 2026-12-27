"""A two-state cocycle on equally spaced phases. All tests rational."""
from fractions import Fraction
from itertools import product
from collections import defaultdict
from functools import lru_cache
from math import prod
import sys

def step_edges(r):
    out=defaultdict(list)
    for g in range(r+1):
        for a,b,c in product(range(2),repeat=3):
            n=2*g-r*a-b+c
            if not 0<=n<=r: continue
            edges=[]
            for j in range(r):
                v,jp=divmod(2*j+b,r)
                s=int(g+j>=r)
                sp=int(n+jp>=r)
                assert 2*s<=a+v+sp<=2*s+1
                if a!=v:
                    action='U' if v==0 else 'L'
                elif s==sp:
                    action='I'
                else:
                    action='0' if sp==0 else '1'
                edges.append((jp,action))
            out[g].append((n,tuple(edges)))
    return out

def go(v,op):
    a,b=v
    if op=='U':return a,b+a
    if op=='L':return a+b,b
    if op=='I':return a,b
    return (a+b,0) if op=='0' else (0,a+b)

@lru_cache(maxsize=None)
def row_ratio(word):
    vals=[]
    for v in [(1,0),(0,1)]:
        for c in word[:-1]:
            v=go(v,c)
        vals.append(Fraction(sum(go(v,word[-1])),sum(v)))
    return max(vals)

def build(r,depth,rule="ratio"):
    out=step_edges(r)
    base=[(g,()) for g in range(r+1)]
    for k in range(depth):
        adj={}
        for key in base:
            g,hist=key
            S=[]
            for to,ops in out[g]:
                h=['']*r
                for i,(j,op) in enumerate(ops):
                    h[j]=(hist[i] if hist else '')+op
                w=prod(row_ratio(x) for x in h)
                node=(to,tuple(x[1:] for x in h) if k else ())
                S.append((node,w,tuple(h)))
            adj[key]=S
        if k+1<depth:
            base={(to,h) for a in adj.values() for (to,_),_,h in a}
    return adj

def test(r,depth,cap=100,margin=Fraction(101,100)):
    adj=build(r,depth)
    v=dict.fromkeys(adj,Fraction(1))
    for t in range(cap):
        nv=v.copy()
        for key,L in adj.items():
            for e,w,info in L:
                nv[e]=max(nv[e],v[key]*(w*w)*margin/(1<<r))
        if nv==v:
            assert all(v[y]*(1<<r)>=v[x]*w*w*margin for x in adj for y,w,_ in adj[x])
            print('ok',r,depth,len(adj),sum(map(len,adj.values())),t,flush=True)
            return True
        v=nv
    print('unresolved',r,depth,len(adj),float(max(v.values()))**(1./cap),flush=True)
    return False

if __name__=='__main__':
    for r in (3,5,7,9,11):
        for d in range(1,7):
            if test(r,d,50):break
        else:raise ValueError(r)
