"""Exact collision counts using ternary differences, checked against direct word lists."""
from math import gcd,log2
from itertools import product
import numpy as np

def direct(l,q):
    x=np.arange(1<<l,dtype=np.int64)
    w=sum((j<<j)*((x>>j)&1) for j in range(l))
    excess=[]
    pairs=[]
    for s in range(q):
        h=np.bincount((x*s-w)%q)
        excess.append(int(h.max()))
        pairs.append(int((h*(h-1)).sum()//2))
    return np.array(excess),np.array(pairs)

def ternary(l,q):
    # Grow signs with the new high sign positive, use one of each pair +/-.
    a=np.zeros(1,dtype=np.int64)
    b=a.copy()
    mult=np.ones_like(a)
    signed=np.zeros(q,dtype=np.int64)
    pairs=np.zeros(q,dtype=np.int64)
    for j in range(l):
        x=a+(1<<j)
        y=b+(j<<j)
        g=np.gcd(q,x)
        ok=y%g==0
        for d in np.unique(g[ok]):
            d=int(d)
            m=q//d
            idx=ok&(g==d)
            inv=np.array([pow(k,-1,m) if gcd(k,m)==1 else 0 for k in range(m)],dtype=np.int64)
            s=(y[idx]//d*inv[x[idx]//d%m])%m
            signed.reshape(d,m)[:]+=np.bincount(s,minlength=m)
            pairs.reshape(d,m)[:]+=np.bincount(s,weights=mult[idx],minlength=m).astype(np.int64)
        if j+1==l:break
        a=np.concatenate((-x,a,x))
        b=np.concatenate((-y,b,y))
        mult=np.concatenate((mult,2*mult,mult))
        pairs*=2
    return signed,pairs

def verify():
    count=0
    for l in range(1,8):
        for q in range(2,86):
            excess,d=direct(l,q)
            a,b=ternary(l,q)
            assert np.array_equal(b,d),(l,q)
            assert np.array_equal(a>0,excess>1)
            count+=q
    for l in range(1,11):
        all_pairs=set()
        for signs in product((-1,0,1),repeat=l):
            a=sum(x<<j for j,x in enumerate(signs))
            b=sum((j*x)<<j for j,x in enumerate(signs))
            all_pairs.add((a,b))
        assert len(all_pairs)==3**l
    print('compared layer residues',count,'difference uniqueness through 10',flush=True)

def large():
    print('q bits length bad_fraction signed_per_s mean_unordered_colliding_pairs')
    for q in (4096,4095,4099,15015,16381,16384,65521,65535,65536):
        n=int(log2(q)+.5)
        k=int(log2(q)/log2(3))
        for l in [k-2,k,k+2]:
            a,b=ternary(l,q)
            print(q,n,l,'%.6f %.6f %.6f'%((a>0).mean(),a.mean(),b.mean()),flush=True)
    print('q length maximum largest_fiber_median mean_log2_max_fiber')
    for q in (1021,1024,1365,4095,4096,4099,8191,8192,9009):
        l=int(log2(q))
        e,_=direct(l,q)
        print(q,l,e.max(),np.median(e),round(float(np.log2(e).mean()),6),flush=True)
if __name__=='__main__':
    verify()
    large()
