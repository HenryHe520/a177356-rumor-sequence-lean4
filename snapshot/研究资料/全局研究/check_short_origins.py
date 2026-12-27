"""Short-interval means: complete cyclic tests plus exact real initial rows."""
from route import compile_local
from random import Random
import ctypes as ct
import numpy as np

def product(u,l,freq):
    y=np.ones_like(freq,dtype=complex)
    for i in range(l):
        y *= (1+np.exp((2j*np.pi)*((freq*((u-i)<<i))%1)))/2
    return y

def Fourier_check(s,h,g):
    k=3*h//5
    d=h-k
    U=np.arange(1<<k,dtype=np.int64)
    fx=s*U-sum(((U>>i)&1)*(i<<i) for i in range(k))
    ii,jj=np.nonzero(((fx[:,None]-fx)%(1<<k)==0)&((U[:,None]^U)&1).astype(bool))
    delta=(fx[ii]-fx[jj])>>k
    freq=np.arange(1<<d)/(1<<d)
    B=np.exp(2j*np.pi*freq[:,None]*delta).sum(axis=1)/(1<<k)
    T=product(s-k,d,freq)
    r=d//2
    assert np.max(abs(T-product(s-k,r,freq)*product(s-k-r,d-r,freq*(1<<r))))<1e-10
    vv=B*abs(T)**2
    actual=g[h][s%(1<<h)]
    prev=g[h-1][s%(1<<(h-1))]
    assert abs(vv.sum()-actual)<1e-9
    assert abs(vv[1::2].sum()-(actual-prev))<1e-9

def actual(t,h,L):
    y=np.arange(t,dtype=np.int64)
    last=None
    for s in range(t+1,t+h+1):
        y=(2*y)%s
        j=s-t
        counts=np.bincount(y,minlength=s)
        sq=counts@counts
        Q=1<<j
        a=Q*L[j][s%Q]
        # reverse multiplicities in all classes, compare with interior
        X=np.arange(Q)
        fx=s*X-sum(((X>>i)&1)*(i<<i) for i in range(j))
        P=np.bincount((-fx)%Q,minlength=Q)
        assert P@P==a
        m=max(0,s-3*Q+1)
        assert np.all(counts[:m]==P[np.arange(m)%Q])
        assert np.all(counts<=P[np.arange(s)%Q])
        assert abs(Q*sq-t*a)<=Q*(5*Q+j)*int(max(P))**2
        last=sq
    return last/t

def main(H=17):
    rng=Random(1604)
    out=np.zeros(1<<H,dtype=np.uint64)
    with compile_local('phase_extrema',('-march=native',)) as lib:
        lib.all_g.argtypes=[ct.c_uint,np.ctypeslib.ndpointer(dtype=np.uint64,flags='C_CONTIGUOUS')]
        lib.all_g.restype=None
        lib.all_g(H,out)
    g=[np.array([0.])]
    L=[np.ones(1)]
    print('h interval_length max_abs_g_mean_error max_abs_L_mean_error rms_L_error')
    for j in range(1,H+1):
        Q=1<<j
        if j==1:
            a=np.array([1.,0.])
        elif j%2:
            a=np.zeros(Q)
            a[::2]=out[Q//2:Q]/(Q//8)
        else:
            a=np.tile(g[j-1],2)
        g.append(a)
        L.append(np.roll(np.tile(L[-1],2),1)+a)
        assert a.sum()==Q/2 and L[j].sum()==(1+j/2)*Q
        if j>=7 and j%2:
            for w in (1<<(j//2),1<<((3*j)//4)):
                def error(z):
                    pref=np.r_[0.,np.cumsum(np.r_[z,z[:w-1]])]
                    return max(abs(pref[w:]-pref[:-w]))/w
                print(j,w,round(error(a-.5),7),round(error(L[j]-1-j/2),7),
                      round(np.mean((L[j]-1-j/2)**2)**.5,7))
    num=0
    for h in range(4,H+1):
        for _ in range(26):
            s=rng.randrange(-8*(1<<h),8*(1<<h))
            Fourier_check(s,h,g)
            num+=1
    print('split Fourier identities',num)
    rows=total=0
    for n in (10,12,14,16):
        for t in range((1<<n)+151,(1<<n)+184):
            actual(t,n-2,L)
            rows+=n-2
            total+=(n-2)*t
    print('row-depths',rows,'initial tests',total)
if __name__=='__main__':
    main()
