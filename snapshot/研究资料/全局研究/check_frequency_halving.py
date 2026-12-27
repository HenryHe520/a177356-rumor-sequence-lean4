"""All-prefix checks of Fourier halving and exact kernel comparison."""
from collections import Counter
from math import pi
import numpy as np

def exact(t,h):
    vals=[0]
    q=1<<h
    for j in range(1,h+1):
        vals=[(2*v+(t+j)*b)%q for v in vals for b in [0,1]]
    return sum(a*a for a in Counter(vals).values())/q

def audit(H,t,h):
    N=1<<H
    q=1<<h
    j=0
    weights=np.ones(1)
    z=np.zeros(1)
    ratio=np.zeros(1)
    hit=np.zeros(1,dtype=bool)
    prod=np.ones(1)
    lens=np.zeros(1,dtype=int)
    for i in range(1,h+1):
        x=np.arange(1<<i,dtype=np.int64)
        f=x/(1<<i)
        zn=np.minimum(f,1-f)
        y=((t+i)*x%(1<<i))/(1<<i)
        c=np.abs(np.cos(pi*y))
        c[y==.5]=0
        ratio_new=np.zeros(len(y))
        ratio_new[1:]=np.sin(pi*y[1:])/zn[1:]
        assert np.all(c*ratio_new<=np.tile(ratio,2)+pi+1e-10)
        weights=np.tile(weights,2)*c*c
        restart=zn>=.25
        lens=np.where(restart,0,np.tile(lens,2)+1)
        prod=np.where(restart,1,np.tile(prod,2)*c)
        first=(zn>0)&(zn<=1/(8*N))&~np.tile(hit,2)
        assert np.all(2*N*prod[first]<=4+pi*(H+3)+1e-10)
        hit=first|np.tile(hit,2)
        ratio,z=ratio_new,zn
        if i==H:
            prefix=weights.copy()
    assert abs(weights.sum()-exact(t,h))<1e-8
    B=np.ones(1<<h)
    for i in range(h,H,-1):
        x=np.arange(1<<i,dtype=np.int64)
        B*=np.cos(pi*(((t+i)*x%(1<<i))/(1<<i)))**2
        B=B[:len(B)//2]+B[len(B)//2:]
    assert abs(np.dot(prefix,B)-weights.sum())<1e-8
    assert B.max()<=B[0]+1e-8 and B.sum()<10*N
    return weights[hit].sum()/weights.sum(),weights[1::2].max(),int(hit.sum())

if __name__=="__main__":
    for H in range(3,12):
        n=1<<H
        h=min(n,H+6)
        ts=sorted({n+((j*77)%n) for j in range(16)}|{2*n-1,n+1})
        res=[audit(H,t,h) for t in ts]
        print("H",H,"h",h,"t count",len(res),"max hit share %.8g"%max(r[0] for r in res),
              "max odd product %.8g"%max(r[1] for r in res),"hit count",sum(r[2] for r in res))
