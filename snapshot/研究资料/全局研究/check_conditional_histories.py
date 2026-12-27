"""Finite integer checks for conditional averages and for one example of a block law."""
from fractions import Fraction
from math import log2
import numpy as np

def digits(h):
    n=1<<h
    W=np.zeros(n,dtype=np.int64)
    for j in range(h):
        W[1<<j:2<<j]=W[:1<<j]+(j<<j)
    return W

def setup(h):
    n=1<<h
    W=digits(h)
    x=np.arange(n)
    def table(s):
        z=(s*x-W)%n
        return np.bincount(2*z+(x&1),minlength=2*n)[(2*z+(x&1))^1]
    return np.array([table(s) for s in range(n)])

def shape(h):
    n=1<<h
    x=np.arange(n)
    Z=setup(h)
    Zprev=setup(h-1)
    a=(h+1)//2
    b=h-a
    A=1<<a
    B=1<<b
    wa=digits(a)
    wb=digits(b)
    za=setup(a)
    checks=0
    ratios=[]
    maxD=0
    for s0 in range(A):
        v=(np.arange(A)*s0-wa)%A
        u,y=np.where((v[:,None]==v[None,:]) & (np.arange(A)[:,None]%2!=np.arange(A)[None,:]%2))
        D=int(max(np.bincount((u-y)%B,minlength=B)))
        ma=int(max(np.bincount(v)))
        vb=((s0-a)*np.arange(B)-wb)%B
        mb=int(max(np.bincount(vb)))
        image=len(set(vb))
        maxD=max(maxD,D)
        for salt in (1,3,7):
            # a phase-dependent, non-product weight on the low and high digits
            mass=17+((s0+salt*((x%A)+1)*(x//A+1)+x//3)%3)
            den=int(sum(mass))
            assert int(max(mass))**32*n**31<=den**32
            Z0=Z[s0::A]
            vd=(Z0-Zprev[(s0+np.arange(B)*A)%(n//2)][:,x%(n//2)])@mass
            lhs=sum(int(t)**2 for t in vd)
            rhs=B*mb**2*D*ma*B*int(mass@mass)
            assert lhs<=rhs
            assert int((Z0>0).sum(0)@mass)<=int(za[s0,x%A]@mass)*image
            assert int(Z0.sum(0)@mass)==int(za[s0,x%A]@mass)*B
            checks+=1
            if rhs: ratios.append(Fraction(lhs,rhs))
    print('l, laws, max D, largest ratio in pointwise second moment bound',h,checks,maxD,max(ratios,default=0))

def bridge(h=9,init=4):
    n=1<<h
    Z=setup(h)
    zmin=Z.min(1)
    assert (np.flatnonzero(zmin)==np.array([0])).all() and zmin[0]==2 and zmin.sum()==2
    # Use Python integers for the count of length-512 words.
    x=np.zeros(n//2,dtype=object)
    x[init]=1
    layers=[x.copy()]
    for i in range(1,n+1):
        y=x.repeat(2)*(Z[i%n]==zmin[i%n])
        x=y[:n//2]+y[n//2:]
        layers.append(x.copy())
    C=int(x[init])
    assert C>1<<367
    # Different recurrence, and direct count from each reconstructed 9-bit word.
    d={init:1}
    for i in range(1,n+1):
        w={}
        for a,c in d.items():
            for bit in (0,1):
                t=2*a+bit
                if Z[i%n,t]==zmin[i%n]:
                    low=t%(n//2)
                    w[low]=w.get(low,0)+c
        d=w
    assert d[init]==C
    q=init
    W=digits(h)
    for i in range(n,0,-1):
        for y in (q,q+n//2):
            if Z[i%n,y]==zmin[i%n] and layers[i-1][y//2]:break
        else: raise AssertionError(i)
        assert sum((i*(j-y)-W[j]+W[y])%n==0 for j in range(1-y%2,n,2))==zmin[i%n]
        q=y//2
    assert q==init
    print('number of length-512 bridges',C)
    print('w, entropy rate',Fraction(int(zmin.sum()),n),log2(C)/n)

if __name__=='__main__':
    for h in range(6,12):shape(h)
    bridge()
