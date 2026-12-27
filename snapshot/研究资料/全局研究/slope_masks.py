"""Upper bounds on simultaneous tails using digit masks."""
from fractions import Fraction
from functools import lru_cache
from math import sqrt
import sys

def elems(M):
    while M:
        r=M&-M
        yield r.bit_length()-1
        M-=r

def dilate(M):
    return sum(3<<(2*i) for i in elems(M))

def models(K,R,ks):
    m=1<<K; all_m=(1<<m)-1
    R=Fraction(R)
    A=R.numerator
    B=R.denominator
    def raw(x):
        return sum((K-i)*(1<<i) for i in elems(x))
    vals=[raw(i) for i in range(m)]
    def good(i,j):
        a=m-1-i
        v=vals[a]+vals[j]
        s=a+j
        for k in ks:
            if v+k*s<2*m:continue
            if A*s>=B*(m<<(k+1)):return False
            for b in range(1-k,K+1):
                if A*(2*m-v+b*s-2*(K+2-b))>=B*(((k+b-1)*m<<(k+1))+(1<<(K+2-b))):
                    return False
        return True
    allow=[sum(1<<j for j in range(m) if good(i,j)) for i in range(m)]
    groups={}
    for i,z in enumerate(allow):groups[z]=groups.get(z,0)|(1<<i)
    top=1<<(m//2)
    @lru_cache(None)
    def canonical(M):
        # Bit reversal here means complement all K letters, not reversing the word.
        r=sum(1<<(m-1-i) for i in elems(M))
        return min(M,r)
    @lru_cache(None)
    def split(M):
        L=dilate(M%(top))
        R=dilate(M//top)
        if not L or not R:return ((0,canonical(L|R)),)
        frontier={R}
        rows=[(g&L,z&R) for z,g in groups.items() if g&L]
        for g,z in rows:
            frontier.update({v&z for v in frontier})
        frontier.add(0)
        result=set()
        for v in frontier:
            a=sum(g for g,z in rows if not v&~z)
            result.add(tuple(sorted((canonical(a),canonical(v)))))
        return tuple(result)
    todo=[all_m]; ix={0:0,all_m:1}
    graph=[[]]
    for M in todo:
        e=[]
        for a,b in split(M):
            for sub in (a,b):
                if sub not in ix:
                    ix[sub]=len(ix)
                    todo.append(sub)
            e.append((ix[a],ix[b]))
        graph.append(e)
    return graph

def run(K,R,ks=range(1,7),iterations=12):
    G=models(K,R,ks)
    print(K,R,'nodes/edges',len(G),sum(map(len,G)),flush=True)
    beta=2**.5
    x=[0.]+[1.]*(len(G)-1)
    for i in range(iterations):
        y=[0.]+[max(x[a]+x[b] for a,b in E)/beta for E in G[1:]]
        print(i+1,round(y[1],8),end=' ')
        if y[1]<1-1e-10:break
        x=[min(t,1.) for t in y]
    print(flush=True)
    return y[1]

if __name__=='__main__':
    for r in sys.argv[2:]:
        run(int(sys.argv[1]),r)
