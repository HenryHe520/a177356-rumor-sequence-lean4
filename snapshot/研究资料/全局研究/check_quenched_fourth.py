"""Exact grouping checks and numerical Fourier checks for the fourth moment."""
from random import Random
import numpy as np

def Fvals(s,h):
    X=np.arange(1<<h)
    return s*X-sum(i*(X&(1<<i)) for i in range(h))

def P(s,h):
    return np.bincount(Fvals(s,h)%(1<<h),minlength=1<<h)

def R(s,h):
    return P(s,h)-np.tile(P(s,h-1),2)

def check(s,h,k):
    N=1<<h
    a,b=1<<k,1<<(h-k)
    low=Fvals(s,k)
    r=R(s-k,h-k)
    cols=np.zeros((2,N),dtype=np.int64)
    sq=np.zeros_like(cols)
    for i,f in enumerate(low):
        t=(2**k*np.arange(b)+f)%N
        cols[i%2,t]+=r
        sq[i%2,t]+=r*r
    whole=R(s,h)
    assert np.all(cols.sum(axis=0)==whole)
    parent=np.sum(R(s-1,h-1)**4)
    assert int(np.sum(cols**4))==2*int(parent)
    pairs=6*int(sq[0]@sq[1])
    H=np.fft.ifft(r*r)
    T=np.fft.ifft(np.bincount(low%N,minlength=N))*b
    assert np.max(abs(T*np.tile(H,a)-np.fft.ifft(sq.sum(axis=0))))<1e-10
    hit=low[:,None]-low
    odd=np.arange(a)
    match=((odd[:,None]^odd)&1).astype(bool)&(hit%a==0)
    offsets=(hit[match]//a)%b
    B=np.fft.ifft(np.bincount(offsets,minlength=b))*b/a
    val=3*(B@abs(H)**2)
    assert abs(val-pairs/N)<1e-9
    g=len(offsets)/a
    assert abs(val.imag)<1e-12 and abs(3*B[0]*abs(H[0])**2-3*g*np.mean(r*r)**2)<1e-10
    L=np.mean(P(s,h)**2)
    V=np.mean(whole**2)
    D=np.mean(whole**4)
    return (D, D-3*L*V*V, D-2*parent/N-pairs/N, pairs/N-3*g*np.mean(r*r)**2)

def main():
    rng=Random(77488)
    print('h k samples mean_D mean_centered mean_abs_centered mean_abs_isolated mean_abs_nonzero_frequency')
    count=0
    for h in range(3,16):
        k=max(1,h//2-1)
        S=range(1<<h) if h<9 else [rng.randrange(1<<h) for _ in range(90)]
        vals=np.array([check(s,h,k) for s in S])
        count+=len(S)
        print(h,k,len(S),*(round(v,7) for v in (np.mean(vals[:,0]),
           np.mean(vals[:,1]),*np.mean(abs(vals[:,1:]),axis=0))),flush=True)
    print('all checks', count)
if __name__=='__main__':
    main()
