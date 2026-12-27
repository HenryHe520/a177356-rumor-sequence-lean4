"""Quartic upper bounds for histories close to the 1:3 relation.
Only integer inequalities determine the certified range.
"""
from collections import defaultdict
from fractions import Fraction
import numpy as np
from functools import lru_cache
from math import isqrt,log2
from pathlib import Path
import argparse
from time import monotonic

BASE=6
ROOT=Path(__file__).parent


def machine():
    C=[(0,0)]
    trans=[]
    for i,(x,y) in enumerate(C):
        for w in (0,1,3,4):
            d=(x+w-2*y)%4
            u=(x+w-d)//2
            v=(y-u)//2
            assert u*2+d==x+w and 2*v+u==y
            if (u,v) not in C:C.append((u,v))
            trans.append((i,d,C.index((u,v))))
    assert len(C)==10
    return C,trans


C,TRANS=machine()


def canonical(x):
    a=sorted((C[i][0],C[i][1],int(w)) for i,w in enumerate(x) if w)
    p,q,_=a[0]
    r,s,_=a[-1]
    return min(tuple((u-p,v-q,w) for u,v,w in a),
               tuple((r-u,s-v,w) for u,v,w in reversed(a)))


def split(row):
    # x/BASE = sum_t (dt/BASE) * (y_t/BASE), each y_t sums to BASE.
    L=sum(row)
    if not L:return []
    cut={0,L}
    w=0
    for x in row:
        w+=BASE*x
        cut.add((-w)%L)
    cuts=sorted(cut)
    ans=[]
    trial=[0]*len(row)
    for lo,hi in zip(cuts,cuts[1:]):
        s=lo
        z=[]
        for i,w in enumerate(row):
            c=(s+BASE*w)//L-s//L
            z.append(c)
            trial[i]+=c*(hi-lo)
            s+=w*BASE
        assert sum(z)==BASE and min(z)>=0
        ans.append((tuple(z),hi-lo))
    assert trial==[BASE*v for v in row]
    return ans


class Mesh:
    def __init__(self,k):
        self.k=k
        self.vec=[]
        index={}
        def state(v):
            key=canonical(v)
            if key not in index:
                index[key]=len(self.vec)
                self.vec.append(v)
            return index[key]
        state((BASE,)+(0,)*(len(C)-1))
        child={}
        forms=[]
        dense=[]
        for start in self.vec:
            a=np.asarray([start],dtype=np.int16)
            for i in range(k):
                z=np.zeros((len(a),4,len(C)),dtype=np.int16)
                for u,d,v in TRANS:z[:,d,v]+=a[:,u]
                a=z.reshape(-1,len(C))
            # The carry count at depth <= 7 is at most BASE * 2**7.
            assert a.sum()==BASE*4**k and a.min()>=0
            rows=[]
            for y in a.tolist():
                key=tuple(y)
                j=child.get(key)
                if j is None:
                    j=child[key]=len(forms)
                    forms.append([(state(v),d) for v,d in split(y)])
                rows.append(j)
            dense.append(rows)
        self.forms=forms
        self.dense=np.int32(dense)
        print("mesh",k,len(self.vec),"child forms",len(forms),flush=True)


def idx(x,y,k):
    a=0
    for _ in range(k):
        d=(x-2*y)%4
        a=4*a+d
        x=(x-d)//2
        y=(y-x)//2
    return a


def deriv(v,k):
    return sum(j*(1<<(j-1)) for j in range(1,k) if (v>>j)&1)


@lru_cache(None)
def blocks(k):
    n=1<<k
    I=np.arange(n,dtype=np.int64)
    D=np.array([deriv(i,k) for i in range(n)])
    # Antichain of exact sets of allowed V-blocks for a fixed residue.
    c=idx(I[:,None]+3*I,D[:,None]+3*D,k)
    sets=defaultdict(set)
    for row in c.tolist():
        for j,w in enumerate(row):sets[w].add(j)
    anti=[]
    for g in sorted(sets.values(),key=len,reverse=True):
        if not any(g<=a for a in anti):anti.append(g)
    mat=np.full((len(anti),max(map(len,anti))),n,dtype=np.int32)
    for i,S in enumerate(anti):mat[i,:len(S)]=sorted(S)
    return I,D,mat


def shifts(k,u,v):
    I,D,anti=blocks(k)
    n=len(I)
    x=I*u
    y=I*v+D*u
    # One representative (c,d) with 0<=c,d<2**k for every residue.
    shift=np.concatenate([idx(x+c,y+I[:,None],k).astype(np.uint16) for c in range(n)])
    assert len(np.unique(shift[:,0]))==n*n
    assert shift.max()<n*n and k<=7
    return shift,anti

def maxrow(values,shift,anti):
    # Nonnegative terms. The whole row majorizes every antichain sum.
    weights=values[shift]
    upper=weights.sum(axis=1)
    n=weights.shape[1]
    if len(upper)<=256:
        a=np.zeros((len(weights),n+1),dtype=np.uint64)
        a[:,:n]=weights
        return int(a[:,anti].sum(axis=-1).max())
    i=int(upper.argmax())
    a=np.zeros(n+1,dtype=np.uint64)
    a[:n]=weights[i]
    best=a[anti].sum(axis=-1).max()
    good=upper>best
    if not good.any():return int(best)
    b=np.zeros((int(good.sum()),n+1),dtype=np.uint64)
    b[:,:n]=weights[good]
    return max(int(best),int(b[:,anti].sum(axis=-1).max()))


def step(mesh,w,shift,anti):
    # Round UP to bound the rational fourth powers, using a common divisor.
    a=[sum(w[i]*d for i,d in form)**4 for form in mesh.forms]
    unit=1<<max(0,max(a).bit_length()-53)
    vals=np.array([(v+unit-1)//unit for v in a],dtype=np.uint64)
    assert int(vals.max())*len(shift[0])<2**63
    return [unit*maxrow(vals[row],shift,anti) for row in mesh.dense]


def certificate(mesh,u,v,depth=5):
    k=mesh.k
    shift,anti=shifts(k,u,v)
    w=[10**8]*len(mesh.vec)
    for i in range(depth):
        z=step(mesh,w,shift,anti)
        if i==0:edge=z
        q=max(Fraction(x,(BASE*t)**4) for x,t in zip(z,w))
        if i+1<depth:
            w=[isqrt(isqrt((x*10**32)//z[0])) for x in z]
    assert min(w)>0
    if q>=1<<(3*k):return None
    # For a block of length k*r the conditional entropy bound has
    # a final step directly to the L1 mass. Check its amortization.
    rate=q/(1<<(3*k))
    cost=5*max(Fraction(x*w[0]**4,(BASE*t*10**8)**4) for x,t in zip(edge,w))/q
    r=1
    while cost*rate**r>1:
        r+=1
        if r>5000:return None
    # Useful uniform rounded-up rational rate and cost for reporting.
    return k*r,q,cost,w


def display(mesh,u,v,depth):
    answer=certificate(mesh,u,v,depth)
    if answer is None:
        print("FAIL",mesh.k,u,v,flush=True)
        return
    h,q,cost,w=answer
    print("cutoff",h,"k",mesh.k,u,v,"exp",round(log2(float(q))/(5*mesh.k),8),
          "cost",round(float(cost),5),flush=True)
    return answer

def family(depth=5):
    # Up to sign there are 64 units modulo B^4. The remaining units
    # are represented modulo B^k for k=5,6 or 7.
    reps=[(u,v) for u in (1,3,5,7) for v in range(16)]
    split={4:{(3,0),(3,13),(5,15)},5:{(3,29),(19,29)},6:{(3,61)},7:set()}
    result={}
    for k in range(4,8):
        mesh=Mesh(k)
        assert len(reps)==len(set(idx(u,v,k) for u,v in reps))
        assert split[k]<=set(reps)
        sub=[]
        for u,v in sorted(reps):
            if (u,v) not in split[k]:
                a=display(mesh,u,v,depth)
                assert a is not None
                result[k,u,v]=a
            else:
                n=1<<k
                lifts=[(u+i*n,(v+j*n+i*k*(n//2))%(2*n))
                       for i in (0,1) for j in (0,1)]
                assert all(idx(x,y,k)==idx(u,v,k) for x,y in lifts)
                assert len(set(idx(x,y,k+1) for x,y in lifts))==4
                sub.extend(lifts)
        reps=sub
    assert not reps and len(result)==82
    assert sum(4**(7-k) for k,u,v in result)==4096
    worst=max((a[0],key) for key,a in result.items())
    print("uniform bound",worst)
    # Account for the slope condition v=-(d/2)u inside each class.
    # Modulo B^k, the coordinates can differ by (2^k, k 2^(k-1)).
    # When k is odd we must allow the second possibility v+2^(k-1).
    pending=defaultdict(list)
    lookup={(k,idx(e*u,e*v,k)):(u,v,h) for (k,u,v),(h,q,cost,w) in result.items()
            for e in (1,-1)}
    for d in range(12,worst[0]+1,2):
        for x in range(1,256,2):
            y=-(d//2)*x
            for k in range(4,8):
                hit=lookup.get((k,idx(x,y,k)))
                if hit:
                    u,v,h=hit
                    if d<h:pending[d].append(x)
                    break
            else:raise AssertionError((d,x))
    print("unresolved d count",len(pending),"largest",max(pending))
    print("unresolved d >= 400",[(d,len(V)) for d,V in pending.items() if d>=400])
    with (ROOT/"quartic_cert.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("k\tu\tv\td_min\tq\tcost\tweights",file=fp)
        for (k,u,v),(h,q,cost,w) in result.items():
            print(k,u,v,h,q,cost,",".join(map(str,w)),sep="\t",file=fp)
    with (ROOT/"quartic_pending.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("d\tcount\todd_units_mod_256",file=fp)
        for d,V in pending.items():print(d,len(V),",".join(map(str,V)),sep="\t",file=fp)
    return result


if __name__=="__main__":
    start=monotonic()
    family()
    print("seconds",round(monotonic()-start,2))
