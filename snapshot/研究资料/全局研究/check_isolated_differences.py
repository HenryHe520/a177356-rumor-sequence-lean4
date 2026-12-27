from collections import defaultdict,deque
import math
G={a: [(2*a+c)%4 for c in range(2) if 2*a+c not in (2,5)] for a in range(4)}
init=frozenset((a,b) for a in G for b in G)
pool=[init];tab={}
for S in pool:
    edges=defaultdict(set)
    for a,b in S:
        for u in G[a]:
            for v in G[b]:
                edges[(u&1)-(v&1)].add((u,v))
    tab[S]={}
    for letter,v in edges.items():
        vs=frozenset(v)
        if vs not in pool:pool.append(vs)
        tab[S][letter]=vs

import sympy as sp
sets=[(1,3,4,10),(5,11),(6,12),(2,7,13),(8,9)]
colors={v:i for i,S in enumerate(sets) for v in S}
assert set(colors)==set(range(1,14)) and len(pool)==14
rows=[]
for i,S in enumerate(pool):
    print('%2d'%i,''.join('%3d'%pool.index(tab[S][a]) if a in tab[S] else '  -' for a in (-1,0,1)))
    row=[0]*len(sets)
    for v in tab[S].values():row[colors[pool.index(v)]]+=1
    rows.append(row)
for S in sets:assert all(rows[v]==rows[S[0]] for v in S)
H=sp.Matrix([rows[S[0]] for S in sets])
e=sp.Matrix([rows[0]])
print(H,'\ninitial',e)
x=sp.symbols('x')
f=x**4-x**3-2*x**2-2*x-1
assert H.charpoly(x).as_expr().expand()==((x-1)*f).expand()
print(sp.factor(H.charpoly(x).as_expr()))
r=float(sp.nsolve(f,2.3))
print('root',r,'exponent',math.log2(r),'entropy bound',.5/math.log2(r))
w=[0]
for l in range(1,17):
    w=[2*a+b for a in w for b in (0,1) if l<3 or (2*a+b)%8 not in (2,5)]
    d=int((e*(H**(l-1))*sp.ones(5,1))[0])
    if l<=12:
        t=[sum(((a>>j)&1)*3**j for j in range(l)) for a in w]
        # Balanced ternary expansion is unique.
        assert d==len({a-b for a in t for b in t})
    print(l,len(w),d)
