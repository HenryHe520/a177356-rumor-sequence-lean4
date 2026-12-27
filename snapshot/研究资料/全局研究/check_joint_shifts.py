"""Check the integral product, exact sparse equations and group splitting.
Here a synthetic tuple deliberately has a zero group and several separate
nonzero groups. The estimates as n tends to infinity are analytic."""
from itertools import combinations, product
from math import sin, pi, prod
from random import Random
import cmath

def nearest(a, b):
    return (a + b//2)//b

def sparse(k,b):
    # Exact expansion (6), combined by exponent.
    def rounded(i):
        return nearest(k,1<<i),nearest(b-i*k,1<<i)
    a=[]; c=[]
    for h in range(max(k.bit_length(),b.bit_length())+20):
        d,x=rounded(h)
        e,y=rounded(h+1)
        r=d-2*e
        s=x-d-2*y
        if r:
            a.append((r,h))
        u=s+(h+1)*r
        if u:
            c.append((u,h))
    assert sum(w<<i for w,i in a)==k
    assert sum(w<<i for w,i in c)==b
    return a,c

def cosabs(k,b,h):
    r=(b-h*k)%(1<<h)
    return sin(pi*(abs(r-(1<<(h-1)))/(1<<h)))

def magnitude(k,b,H,tail=None):
    if tail is None:
        return prod(cosabs(k,b,h) for h in range(1,H+1))
    a,c=sparse(k,b)
    out=1
    for h in range(1,H+1):
        kk=sum(v<<i for v,i in a if i<h<=i+tail)
        bb=sum(v<<i for v,i in c if i<h<=i+tail)
        out*=cosabs(kk,bb,h)
    return out

def direct():
    rng=Random(177356)
    for H in range(1,12):
        for _ in range(20):
            k,b=rng.randrange(-200,201),rng.randrange(-200,201)
            sparse(k,b)
            digits=[(b-h*k)<<(H-h) for h in range(1,H+1)]
            z=sum(cmath.exp(2j*pi*(sum(a for a,j in zip(digits,x) if j)%(1<<H))/(1<<H))
                  for x in product((0,1),repeat=H))/(1<<H)
            assert abs(abs(z)-magnitude(k,b,H))<1e-12
    print("220 finite products vs direct sums; sparse identities OK")

def det(matrix):
    if not matrix:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in matrix[1:]])
               for j,x in enumerate(matrix[0]))

def trim(m,cols):
    return [[row[i] for i in cols] for row in m]

def nonzero_support(v):
    return [i for i in range(abs(v).bit_length()) if (abs(v)>>i)&1]

def split():
    # Four input directions, three requiring the two bands together,
    # and a fourth direction from an exact cancellation.
    n=5000
    d=2068
    b0=3
    S=(1<<n)+(1<<(n-d))+b0
    shifts=[600,1200,1800]
    bases=[60,61]+[n-d+x for x in shifts]+[n+x for x in shifts]
    coeffs=[-2,1,1,1,1,1,1,1]
    r=len(bases)
    def row(p):
        h=[p[0],p[0]]+list(p[1:])+list(p[1:])
        v=[c<<hh for c,hh in zip(coeffs,h)]
        F=sum(vv<<bb for vv,bb in zip(v,bases))
        k=nearest(F,S)
        b=F-S*k
        assert k==sum(1<<(x+j) for x,j in zip(shifts,p[1:]))
        assert b==-b0*k
        return v+[k,b]
    rows=[row(tuple(2*int(i==j) for j in range(4))) for i in range(4)]
    cols=[0,2,3,4]
    base=trim(rows,cols)
    D=det(base)
    assert D
    C=[[(-1)**(i+j)*det([v[:j]+v[j+1:] for a,v in enumerate(base) if a!=i])
        for j in range(4)] for i in range(4)]
    Q={i:[sum(C[t][j]*rows[t][m] for t in range(4)) for m in range(r+2)]
       for j,i in enumerate(cols)}

    tol=110
    H=2300
    ma=0; mi=1
    checked=0
    for p in product((0,2,6),repeat=4):
        z=row(p)
        atoms=sparse(*z[r:])
        nodes=[(i,p[max(0,i-1) if i<5 else i-4],z[i]) for i in range(r)]
        for j,a in enumerate(atoms):
            for v,h in a:
                nodes.append((r+j,h,v<<h))
        parent=list(range(len(nodes)))
        def root(i):
            while parent[i]!=i:
                i=parent[i]
            return i
        def edge(i,j):
            parent[root(i)]=root(j)
        for j in range(r+2):
            exps=[(h+e,i) for i,(index,h,value) in enumerate(nodes) if index==j for e in nonzero_support(D)]
            exps.extend((nodes[i][1]+e,i) for i in cols for e in nonzero_support(Q[i][j]))
            exps.sort()
            for (a,i),(b,l) in zip(exps,exps[1:]):
                if b-a<=tol:
                    edge(i,l)
            assert D*z[j]==sum(z[i]*Q[i][j] for i in cols)
        for i,j in combinations(range(r,len(nodes)),2):
            if abs(nodes[i][1]-nodes[j][1])<=tol:
                edge(i,j)
        groups={}
        for i,(index,h,value) in enumerate(nodes):
            groups.setdefault(root(i),[0]*(r+2))[index]+=value
        # Non-irreducible sparse representations can produce entirely
        # empty coordinates. Remove any such all-zero group.
        groups=[v for v in groups.values() if any(v)]
        assert len(groups)==4
        for g in groups:
            assert all(D*g[j]==sum(g[i]*Q[i][j] for i in cols) for j in range(r+2))
            ff=sum(vv<<bb for vv,bb in zip(g,bases))
            assert ff==S*g[-2]+g[-1]
            assert nearest(ff,S)==g[-2]
        if p[0]==0:
            full=magnitude(*z[r:],H)
            partial=prod(magnitude(*g[r:],H) for g in groups)
            cut=magnitude(*z[r:],H,tail=tol)
            assert abs(full-partial)<=1e-11*full+2**(-90) and abs(full-cut)<=1e-11*full+2**(-90)
            ma=max(ma,full); mi=min(mi,full)
        checked+=1
    assert ma>0
    print("n",n,"rank",len(rows),"D",D,"positions",r,"components",len(groups),
          "rows",checked,"min/max product",mi,ma)

if __name__=="__main__":
    direct()
    split()
