"""Independently check the quartic certificate from the saved integer weights."""
from quartic_history import (Mesh, BASE, ROOT, C, idx, step, shifts, blocks, Fraction, deriv)
import csv
from random import Random
from collections import Counter, defaultdict


def rem(x,y,k):
    n=1<<k
    return x%n,(y-(x//n)*k*(n//2))%n


def cross(mesh,rng):
    k=mesh.k
    n=1<<k
    digits=[(x,deriv(x,k)) for x in range(n)]
    raw=[(x+3*u,y+3*v) for x,y in digits for u,v in digits]
    rep={}
    for x in range(n):
        for y in range(n):
            s=idx(x,y,k)
            assert s not in rep
            rep[s]=(x,y)
    pairs=defaultdict(set)
    for l,(x,y) in enumerate(raw):pairs[rem(x,y,k)].add(l%n)
    anti=[set(map(int,t))-{n} for t in blocks(k)[2]]
    assert all(any(p<=s for s in anti) for p in pairs.values())
    # Recover normalized carry rows by direct integer quotient instead of one-step transitions.
    for i in [0,*rng.sample(range(1,len(mesh.vec)),3)]:
        by=Counter()
        for j,w in enumerate(mesh.vec[i]):
            if w:
                a,b=C[j]
                for x,y in raw:by[rem(x+a,y+b,k)]+=w
        for t,key in enumerate(mesh.dense[i]):
            total=sum(d for j,d in mesh.forms[int(key)])
            assert total==by[rep[t]]
    print("independent mass",k,4*n*n,"antichain",len(anti),flush=True)


def replay():
    rng=Random(18569)
    with (ROOT/"quartic_cert.tsv").open(encoding="ascii") as fp:
        rows=list(csv.DictReader(fp,delimiter="\t"))
    seen={}
    for k in range(4,8):
        m=Mesh(k)
        cross(m,rng)
        n=1<<k
        for row in rows:
            if int(row["k"])!=k:continue
            u,v,h=[int(row[s]) for s in ("u","v","d_min")]
            w=list(map(int,row["weights"].split(",")))
            assert h%k==0 and len(w)==len(m.vec) and min(w)>0
            q,cost=map(Fraction,(row["q"],row["cost"]))
            assert q<8**k and cost*(q/8**k)**(h//k)<=1
            mat,anti=shifts(k,u,v)
            for t in range(256):
                i=rng.randrange(n*n)
                b=rng.randrange(n)
                s=mat[i,b]
                z=rem(i//n+u*b,i%n+u*deriv(b,k)+v*b,k)
                assert idx(*z,k)==s
            z=step(m,w,mat,anti)
            edge=step(m,[10**8]*len(w),mat,anti)
            for i,t in enumerate(w):
                assert z[i]<=q*(BASE*t)**4
                assert 5*edge[i]*w[0]**4<=q*cost*(BASE*t*10**8)**4
            for sign in (1,-1):
                key=k,rem(sign*u,sign*v,k)
                assert key not in seen
                seen[key]=h
    def cutoff(u,v):
        s=[seen[k,rem(u,v,k)] for k in range(4,8) if (k,rem(u,v,k)) in seen]
        assert len(s)==1
        return s[0]
    hist=Counter(cutoff(x,y) for x in range(1,128,2) for y in range(128))
    assert sum(hist.values())==8192
    bound=max(hist)
    left={}
    for d in range(12,bound+1,2):
        ok=[x for x in range(1,256,2) if d<cutoff(x,-d//2*x)]
        if ok:left[d]=ok
    with (ROOT/"quartic_pending.tsv").open(encoding="ascii") as fp:
        ref={int(row["d"]):list(map(int,row["odd_units_mod_256"].split(",")))
             for row in csv.DictReader(fp,delimiter="\t")}
    assert left==ref
    print("confirmed",len(rows),"classes",sum(hist.values()),"units",
          "uniform",bound,"remaining d",len(left),"last",max(left),left[max(left)])


if __name__=="__main__":
    replay()
