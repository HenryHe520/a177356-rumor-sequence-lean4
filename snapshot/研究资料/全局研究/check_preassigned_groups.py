"""Finite equalities for preassigned targets; exact counts for selected layers."""
from collections import Counter
from itertools import product

def W_table(h):
    w=[0]
    for i in range(h):
        w += [v+(i<<i) for v in w]
    return w

def source_sets(n,l,w,Y):
    D=[]
    for j in range(l+1):
        Q=1<<j
        a=Q*Y//n
        z=Q*Y-(n+j)*a+w[a]
        assert 0<=z<=n-10*Q
        adj=[]
        for x in range(Q):
            u=(n+j)*(x-a)-w[x]+w[a]
            if (not j or (x-a)&1) and u%Q==0:
                adj.append(u//Q)
        D.append(set(adj))
    return D

def early_trial():
    w=W_table(9)
    c=0
    total=0
    for n in [196,283,372,414,571,681,877]:
        for Y in [0,n//7,n//3,2*n//3,n//5]:
            l=3
            try:D=source_sets(n,l,w,Y)
            except AssertionError:continue
            for word in product(range(4),repeat=l):
                for v in range(Y,Y+2):
                    y=v
                    images={x:{x} for x in range(n+2)}
                    seen={v}
                    normal=list(range(n))
                    for j,e in enumerate(word,1):
                        i=n+j
                        y=(2*y+e)%i
                        shifted={v+x for x in D[j]}
                        out={}
                        for value,A in images.items():
                            a=2*value+e
                            for u in (a,a-i):
                                if 0<=u<=i+1:out.setdefault(u,set()).update(A)
                        images=out
                        normal=[(2*x+e)%i for x in normal]
                        assert images[y]-seen==shifted
                        assert {x for x,z in enumerate(normal) if z==y}-seen==shifted
                        seen.update(shifted)
                        c+=1
                        total+=len(shifted)
    print('early target rows, new sources',c,total,flush=True)

def obs(H):
    # The low-bit table at depth j of all odd histories ending at 0 and 1.
    N=1<<H
    w=W_table(H)
    r0=Counter()
    r1=Counter()
    for x in range(1,N,2):
        z=pow(x,-1,N)
        r0[w[x]*z%N]+=1
        r1[(w[x]-1)*z%N]+=1
    for r in (r0,r1):
        assert sum(r.values())==N//2
    # j=H-3,...,H. Union of a necessary condition for a new
    # meeting with v in 0,1,2 and e in 0,1,2,3.
    bad=set()
    for j in range(H-3,H+1):
        Q=1<<j
        for a in range((5*Q-3)//N+1):
            for x in range(1-a%2,Q,2):
                u=(w[x]-w[a])*pow(x-a,-1,Q)%Q
                for d in range((u-j)%Q,N,Q):
                    if a*(N+d)<=5*Q-3:bad.add(d)
    def counts(t):return (len(t),len(t.keys()&bad),sum(v for u,v in t.items() if u in bad))
    print(H,N,len(bad),*counts(r0),*counts(r1),flush=True)

if __name__=='__main__':
    early_trial()
    print('H N excluded reachable0 excluded0 weighted_excluded0 reachable1 excluded1 weighted_excluded1')
    for H in range(9,20):obs(H)
