"""Finite checks of joint limits with the very same layer for every column."""
from route import compile_local
from construct_window_controls import forward
from check_local_shift import back
from random import Random
import numpy as np
import ctypes as ct
from collections import Counter
import sys

def test(lib,h,samples,rng):
    N=1<<(2*h)
    layers=[N+rng.randrange(N) for _ in range(samples)]
    starts=[0,N//3,1<<(2*h-h//4),1<<(2*h-h//2),1<<(2*h-3*h//4),1]
    if h==8:starts+=[N-1,N//2+35]
    nc=len(starts)
    nwords=(2*h+63)//64+1
    def words(x):
        return np.ascontiguousarray(np.array([[(u>>(64*j))%2**64 for j in range(nwords)] for u in x],dtype=np.uint64))
    inp=words(layers)
    y=words(starts)
    out=np.zeros((samples,nc),dtype=np.uint32)
    cnt=np.zeros((nc,nc),dtype=np.uint32)
    C=getattr(lib,'run'+str(h))
    u=ct.c_uint32
    a=np.ctypeslib.ndpointer(np.uint64,flags='C_CONTIGUOUS')
    b=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS')
    C.argtypes=[u,u,u,a,a,u,b,b]
    C.restype=None
    C(h,samples,nc,inp,y,8192,out,cnt)
    assert out.min()>=1
    for i in range(5):
        m=layers[i]
        if h==8 and i==0:
            hist=Counter(forward(m,j,h,False)[0] for j in range(m))
        for j,r in enumerate(starts):
            z=forward(m,r,h,False)[0]
            assert len(back(m,z,h))==out[i,j]
            if h==8 and i==0:
                assert hist[z]==out[i,j]
    print('h',h,'samples',samples,'targets',nc,'target coalescences',int(cnt.sum()),'python checks',5*nc,flush=True)
    cols=out[:,:6].astype(float)/h
    print('mean range',round(cols.mean(0).min(),5),round(cols.mean(0).max(),5),
      'var range',round(cols.var(0).min(),5),round(cols.var(0).max(),5))
    print('with zero',np.round(np.corrcoef(cols.T)[0,1:],6).tolist(),flush=True)
    if h==8:print("all forward inputs checked at",layers[0],flush=True)

def run(scale):
    rng=Random(1773562301)
    print('First six targets: 0, floor(N/3), N/2^(h/4), N/2^(h/2), N/2^(3h/4), 1; N=4^h')
    print('limiting correlations with zero: 0, .0625, .25, .5625, 1')
    with compile_local('joint_basin',('-march=native',)) as lib:
        for h,samples in [(8,2000),(32,12000),(64,12000),(128,12000),(256,8000)]:
            test(lib,h,max(8,int(samples*scale)),rng)
if __name__=='__main__':run(float(sys.argv[1]) if len(sys.argv)>1 else 1)
