"""Exact maximum reverse depths, truncated only at the indicated depth.
For each layer, all y from 1 through K are included.
"""
from check_local_shift import back,forward
from route import compile_local
import numpy as np
import ctypes as ct
from random import Random
from math import log
import sys

def initialize(lib):
    f=lib.history_depth
    a=np.ctypeslib.ndpointer(np.uint64,flags='C_CONTIGUOUS')
    u=ct.c_uint32
    b=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS')
    f.argtypes=[u,u,u,a,a,a,b,b]
    f.restype=None
    return f

def roots(m,h):
    by={0:[0]}
    for r in back(m,0,h):
        if not r:continue
        z=r
        for i in range(1,h+1):
            z=(2*z)%(m+i)
            if not z:
                by.setdefault(i,[]).append(r)
                break
        else:raise AssertionError("missing death")
    return by

def depths(f,m,h,K,D):
    assert 2**(h+D+1)+2**h*K<m
    by=roots(m,h)
    w=(D+63)//64
    mask=(1<<(64*w))-1
    def pack(lst):
        return np.frombuffer(b''.join((int(r)&mask).to_bytes(w*8,'little') for r in lst),dtype=np.uint64)
    levels=pack(range(m,m-D,-1))
    stack=np.empty((D+1,w),np.uint64)
    nxt=np.zeros(D+1,np.uint32)
    out={}
    for i,us in by.items():
        v=np.empty(K,np.uint32)
        f(D,K,len(us),levels,pack(us),stack,nxt,v)
        out[i]=v
    return by,out

def direct(f,rng):
    checks=0
    for h in [4,7,11,14]:
        for D in [5,17,63,64,65,100,127,128,129,197]:
            K=7
            N=1<<(h+D+4)
            m=N+rng.randrange(N)
            by,out=depths(f,m,h,K,D)
            for y in range(1,K+1):
                root=forward(m,y,h,False)[0]
                assert root==y<<h
                depths_y={i:0 for i in by}
                for i,us in by.items():
                    vals=[r+y for r in us]
                    for s in range(m,m-D,-1):
                        vals=[(v+b)//2 for v in vals for b in (0,s)
                              if not (v+b)%2 and 1<=(v+b)//2<=s-1]
                        if not vals:break
                        depths_y[i]+=1
                    assert depths_y[i]==out[i][y-1]
                    checks+=1
                d=max(depths_y.values())
                assert back(m-d,root,h+d)
                if d<D:
                    assert not back(m-d-1,root,h+d+1)
    print('direct checks',checks,flush=True)

def sample(f,rng,h,K,L,dscale=12):
    from time import perf_counter
    st=perf_counter()
    D=h*dscale
    N=1<<(h+D+4)
    med=[]
    frac=[]
    nzero=0
    cens=0
    steps=0
    quant=[2.,4.,4/log(2),8.,12.]
    for _ in range(L):
        m=N+rng.randrange(N)
        by,out=depths(f,m,h,K,D)
        B=sum(len(u) for i,u in by.items() if i)
        if B==0:
            nzero+=1
            continue
        if 12*B>=D:cens+=1
        V=np.stack([v for i,v in out.items() if i]).max(0)
        R=np.maximum(V,out[0])
        med.append([np.median(V)/B,np.median(R)/B])
        good=[]
        for q in quant:
            good.append([(V<=q*B).mean(),(R<=q*B).mean()] if q*B<D else [np.nan,np.nan])
        frac.append(good)
        steps+=len(by)-1
    print('h',h,'K',K,'layers',L,'B zero',nzero,'12B beyond cutoff',cens,
          'nonempty steps',steps,'seconds',round(perf_counter()-st,2),flush=True)
    a=np.array(med)
    print('median of within-layer sample medians (new,all, capped)',np.round(np.median(a,axis=0),4).tolist())
    vals=np.array(frac)
    for j,q in enumerate(quant):
        v=vals[:,j,:]
        v=v[~np.isnan(v).any(1)]
        print('threshold',round(q,5),'used',len(v),'new,all',np.round(v.mean(0),5).tolist(),
              'rmse',np.round(np.sqrt(((v-np.exp(-4/q))**2).mean(0)),5).tolist(),
              'limit',round(np.exp(-4/q),5),flush=True)

def run(scale):
    rng=Random(1773562409)
    with compile_local('basin_depth',('-march=native',)) as lib:
        f=initialize(lib)
        direct(f,rng)
        for h,K,L in [(16,96,300),(32,96,200),(64,80,140),(128,64,100)]:
            sample(f,rng,h,K,max(4,int(L*scale)))

if __name__=='__main__':run(float(sys.argv[1]) if len(sys.argv)>1 else 1)
