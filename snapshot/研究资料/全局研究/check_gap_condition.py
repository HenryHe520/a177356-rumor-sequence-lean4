"""Finite, independent checks for the complete earlier-origin event."""
import numpy as np
from fractions import Fraction as F
from collections import Counter

def weights(h):
    w=[0]
    for j in range(h):w.extend([t+(j<<j) for t in w])
    return w

def odd_history(h, a):
    m=1<<h
    x=np.arange(1,m,2,dtype=np.int64)
    inv=x.copy()
    for _ in range(4):
        inv=inv*(2-x*inv) & (m-1)
    assert np.all((x*inv)&(m-1)==1)
    w=np.zeros(m//2,dtype=np.int64)
    for j in range(1,h):
        w+=j*(x & (1<<j))
    layer=((w-a)*inv)&(m-1)
    return np.bincount(layer,minlength=m).astype(np.int32)

def empty(g,H,y,include_start=True):
    assert y&1
    a=odd_history(g,y)==0 if include_start else np.ones(1<<g,bool)
    for j in range(1,H+1):
        a=np.tile(a,2)
        a&=np.roll(odd_history(g+j,y<<j)==0,-j)
    return a

def direct(h):
    M=1<<h
    x=np.arange(M,dtype=np.int64)
    w=np.array(weights(h))
    result={}
    for g in range(1,h):
        for y in [1,3,11]:
            result[g,y]=np.roll(empty(g,h-g,y),h-g)
    for s in range(M):
        f=(s*x-w)&(M-1)
        hist=np.bincount(f,minlength=M)
        for (g,y),a in result.items():
            c=(-y<<(h-g))&(M-1)
            assert (hist[c]==0)==a[s]
        # h-bit zero count doubles exactly when the opposite half is missed.
        assert (2*np.count_nonzero((f[:M//2]&(M//2-1))==0)==hist[0])==result[1,1][s]
    assert np.array_equal(empty(1,h-1,1,False),empty(1,h-1,1))
    return M*len(result)

def physical(g,H,y):
    h=g+H
    M=1<<h
    a=empty(g,H,y)
    for T in range(2*(1<<H)*(y+(1<<g)),2*(1<<H)*(y+(1<<g))+M):
        r=np.arange(T-g+1,dtype=np.int64)
        for i in range(T-g+1,T+H+1):
            r=2*r%i
        assert (not np.any(r==y<<H))==bool(a[T%M])
    return M

def prediction(g,H):
    h=g+H
    x=empty(g,H,1)
    full=int(x.sum())
    print("g,Q, full count, end phase count, late only",g,h,full,len(x),int(empty(g,H,1,False).sum()))
    k=g+1
    for t in sorted(set([0,k//2,k,min(k+k//2,h),h])):
        a=x.reshape(-1,1<<t).sum(axis=0,dtype=np.int64)
        r=F(t,k); L=F(h,k); b=max(F(1),r)
        e=F(full,1<<h)
        v=F(int((a*a).sum()),1<<(2*h-t))
        u=F(int((a==(1<<(h-t))).sum()),1<<t)
        moment=1/(b*b)*((b+r)/(L+r))**4
        assert e*e<=v<=e
        print(" t,mean,E2,limiting E2,exact certainty",t,float(e),float(v),round(float(moment),8),float(u),flush=True)

if __name__ == "__main__":
    print("phase tests", sum(direct(h) for h in range(2,13)))
    print("physical tests",sum(physical(g,H,y) for g in range(1,6)
          for H in range(1,10-g) for y in [1,3,5]))
    for k in (4,7,9,11):
        prediction(k-1,k+1)
    print("passed")
