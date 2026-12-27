"""Integer-only certificates for inverse words averaged along phase fibers."""
from math import gcd
from collections import defaultdict
from itertools import product
def table(a,b,h):
    # a odd, h even. No FFT or floating point.
    assert a%2 and h%2==0
    n=1<<h
    w=[sum(j*(1<<(j-1)) for j in range(1,h) if x>>j&1) for x in range(n)]
    C=[[0]*n for _ in range(n)]
    for x,xx in enumerate(w):
        for y,yy in enumerate(w):
            C[(a*x+b*y)%n][(a*xx+b*yy)%n]+=1
    E={(0,0):1}
    for i in range(h):
        T=defaultdict(int)
        for (x,y),f in E.items():
            for u,v in product([0,1],repeat=2):
                T[(2*x+a*u+b*v)%n,(2*y+x)%n]+=f
        E=T
    assert all(C[x][y]==E[x,y] for x,y in product(range(n),repeat=2))
    s=a+b
    row=[[max(C[x-j][y] for j in range(s)) for y in range(n)] for x in range(n)]
    return [[max(row[x][y-j] for j in range(s)) for y in range(n)] for x in range(n)]
def phases(a,b,h):
    n=1<<h
    G=table(a,b,h)
    Y=max(map(sum,G))
    print('a b h',a,b,h,'row sum max',Y,'largest single',max(map(max,G)))
    quot=1
    while ((quot+1)*Y)**5>=((quot*n)**5<<(3*h)):quot+=1
    used=[]
    for q in range(3,quot*n,2):
        t,r=divmod(q,n)
        if ((t+1)*Y)**5<q**5<<(3*h):continue
        assert r
        v=pow(q,-1,n)
        A=0
        for line in G:
            z=[line[(v*j)%n] for j in range(n)]
            val=t*sum(line)+sum(z[:r])
            A=max(A,val)
            for j in range(n-1):
                val+=z[(r+j)%n]-z[j]
                A=max(A,val)
        used.append((q,A))
        if A**5<q**5<<(3*h):continue
        P=0
        for line in G:
            z=[max(1,line[(v*j)%n]) for j in range(q+n)]
            for j in range(n):
                p=1
                for k in range(j,j+q):p*=z[k]
                P=max(P,p)
        assert P**5<1<<(3*h*q)
        print('geometric test Q, product (zero replaced by one)',q,P)
    print('full wrap bound from Q',quot*n,'narrow scan',len(used),'Q',used[0][0],used[-1][0],
          'first four',used[:4])
def integer_graph(a,b):
    S=a+b
    edges=[]
    states=list(product(range(1,S),repeat=2))
    for p,k in states:
        for u,v in product([0,1],repeat=2):
            y=2*p-k,2*k-a*u-b*v
            if y in states:edges.append(((p,k),y,(u,v)))
    if (a,b)==(3,4):
        reach={(s,t) for s,t,bits in edges}
        for w in states:
            reach|={(s,t) for s,t in product(states,repeat=2) if (s,w) in reach and (w,t) in reach}
        cycles=[(s,t,u) for s,t,u in edges if (t,s) in reach]
        assert len(cycles)==6
        print('cycle edges',cycles)
        return
    if a==b:
        assert len(edges)==2
        print('equal case',edges)
        return
    f={s:1 for s in states}
    for j in range(1,101):
        g={s:0 for s in states}
        for s,t,u in edges:g[t]+=f[s]
        f=g
        if not j%5 and max(f.values())<1<<(3*j//5):
            print('integer predecessor bound',a,b,j,max(f.values()))
            return
    raise ArithmeticError
if __name__=='__main__':
    for a,b,h in [(1,1,6),(1,3,6),(1,4,6),(3,4,8)]:
        phases(a,b,h)
        integer_graph(a,b)
