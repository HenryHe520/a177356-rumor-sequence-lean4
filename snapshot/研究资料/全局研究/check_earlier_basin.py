"""Finite checks of joint limits with the very same layer for every column."""
from route import compile_local
from construct_window_controls import forward
from check_local_shift import back
from random import Random
import numpy as np
import ctypes as ct
import sys

def test(lib,h,samples,rng):
    N=1<<(3*h)
    layers=[N+rng.randrange(N) for _ in range(samples)]
    q=1<<(5*h//2)
    starts=[0,1,1<<(h//2),1<<h,q+1,q+(1<<(h//2)),q,N//3]
    nc=len(starts)
    nwords=(3*h+63)//64+1
    def words(x):
        return np.ascontiguousarray(np.array([[(u>>(64*j))%2**64 for j in range(nwords)] for u in x],dtype=np.uint64))
    inp=words(layers)
    y=words(starts)
    out=np.full((samples,nc),2**32-1,dtype=np.uint32)
    cnt=np.zeros((nc,nc),dtype=np.uint32)
    C=getattr(lib,'run'+str(h))
    u=ct.c_uint32
    a=np.ctypeslib.ndpointer(np.uint64,flags='C_CONTIGUOUS')
    b=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS')
    C.argtypes=[u,u,u,a,a,u,b,b]
    C.restype=None
    C(h,samples,nc,inp,y,8192,out,cnt)
    assert out.max()<2**32-1
    for i in range(6):
        m=layers[i]
        for j,r in enumerate(starts):
            z=forward(m,r,h,False)[0]
            val=len(back(m-h,z,2*h))-len(back(m-h,r,h))
            assert val==int(out[i,j])
    print('h',h,'samples',samples,'targets',nc,'target coalescences',int(cnt.sum()),'python checks',6*nc,flush=True)
    cols=out.astype(float)/h
    print('mean range',round(cols.mean(0).min(),5),round(cols.mean(0).max(),5),
      'var range',round(cols.var(0).min(),5),round(cols.var(0).max(),5))
    print('corr',np.round(np.corrcoef(cols.T)[0,1:],6).tolist())
    both=((out[:,:1]==0)&(out==0)).mean(axis=0)
    print('empty freq',round(both[0],6),'both',np.round(both[1:],6).tolist())
    print('laplace(1,2)',np.round(np.exp(-cols[:,:1]-2*cols[:,1:]).mean(0),6).tolist(),flush=True)

def run(scale):
    rng=Random(1773562407)
    print('N=8^h; g=h; q=N/2^(h/2); r=2^(h/2). Targets: 0, 1, r, r^2, q+1, q+r, q, floor(N/3)')
    pairs=[(1,0),(1,.5),(1,1),(.5,0),(.5,.5),(.5,1),(0,0)]
    def lap(t,a):
        s=4/(5-a)+8/(6-2*a)
        return (((4+a*s)/(4+(t+a)*s))*((5+t)/6)*((6+2*t)/8))**2
    print('limit mean 0.5, variance .375, empty freq .25')
    print('limit corr',np.round([t*(t+2*a)/3 for t,a in pairs],6).tolist())
    print('limit both',np.round([((1+a)/(2*t+1+a))**2*((1+t)/2)**4 for t,a in pairs],6).tolist())
    print('limit laplace(1,2)',np.round([lap(t,a) for t,a in pairs],6).tolist(),flush=True)
    with compile_local('earlier_basin',('-march=native',)) as lib:
        for h,samples in [(8,4096),(32,40000),(64,30000),(128,20000)]:
            test(lib,h,max(8,int(samples*scale)),rng)
if __name__=='__main__':run(float(sys.argv[1]) if len(sys.argv)>1 else 1)
