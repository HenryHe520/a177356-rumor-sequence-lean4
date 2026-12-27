"""Biased layers and visible odd denominators. Exact integer walks."""
from random import Random
from cmath import exp
from math import tau
import numpy as np

def digits(x,J,L):
    assert J>=64
    z=np.frombuffer(x.to_bytes((x.bit_length()+7)//8+16,'little'),dtype=np.uint8)
    j=np.arange(J,J+L,dtype=np.int64)
    w=np.lib.stride_tricks.sliding_window_view(z,8).view('<u8').reshape(-1)
    vals=w[(j-54)//8]>>((j-54)%8).astype(np.uint64)
    return (vals&np.uint64((1<<54)-1)).astype(float)/(1<<54)

def positive_mu(k):
    v=1+0j
    for j in range(1,70):
        v*=.75+.25*exp(1j*tau*k/2**j)
    return v

def run(H,L):
    J=H+128
    rng=Random(1773562411)
    R=((1<<(L+3))+(rng.getrandbits(L)&rng.getrandbits(L)))<<J
    M=15*R
    ps=[1,3,5]
    z=[p*R for p in ps]
    p=ps[:]
    u=digits(M,J,L)
    check=0
    err=0.
    print('H',H,'columns',L,'skip through bit',J-1,'layer bit length',M.bit_length(),flush=True)
    for i in range(H+1):
        for k,v in enumerate(z):
            assert 0<v<M+i
            assert abs(v-p[k]*R)<2**(i+1)
            if i not in {0,1,2,3,H-1,H}:continue
            a=digits(v,J,L)
            for j in (J,J+1,J+L//2,J+L-1):
                assert abs(a[j-J]-((v>>(j-54))%(1<<54))/(1<<54))<1e-15
            f=np.exp((1j*tau)*a).mean()
            r=np.exp((1j*tau)*(15*a-p[k]*u)).mean()
            err=max(err,abs(f-positive_mu(p[k])))
            assert abs(r-1)<1e-12
            check+=1
            if i==H:
                print('start',ps[k],'numerator',p[k],'abs coefficient',round(float(abs(f)),8),
                      'limit',round(abs(positive_mu(p[k])),8),'locked error',float(abs(r-1)))
        if i==H:break
        for k in range(3):
            b,z[k]=divmod(2*z[k],M+i+1)
            assert b==(2*p[k])//15
            p[k]=2*p[k]%15
    print('bit checks',check*4,'largest complex discrepancy',round(float(err),8),flush=True)
if __name__=='__main__':
    run(80,1<<14)
    run(512,1<<18)
    run(1024,1<<20)
