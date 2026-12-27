"""Seeded simulation of formal history counts, with an independent Python check."""
import ctypes as ct
import numpy as np
import argparse
from route import compile_local

I=ct.c_uint32
ptr=ct.c_void_p


def reference(s,v,h):
    paths=[v]
    ans=[]
    for j in range(h):
        paths=[(x+b*(s-j))//2 for x in paths for b in (0,1) if (x+b*(s-j))%2==0]
        if (j+1)&j==0: ans.append(len(paths))
    return ans


def sample(lib,layers,values,h):
    stride=h.bit_length()
    n=len(layers)
    cap=max(256,h*8)
    while True:
        scratch=np.empty(2*cap*((h+63)//64),np.uint64)
        out=np.zeros((n,stride),np.uint32)
        r=lib.sample(n,h,cap,layers.ctypes.data,values.ctypes.data,
            scratch.ctypes.data,out.ctypes.data,stride)
        if not r:return out
        if r!=-1:raise RuntimeError(r)
        cap*=2
        assert cap<=1<<20


def test(lib,rng):
    checked=0
    for h in [8,9,31,63,64,65,127,128,129,256,511,512]:
        size=(350,(h+63)//64)
        a=rng.bit_generator.random_raw(size)
        b=rng.bit_generator.random_raw(size)
        # Include small layer parameters, underflows and full-width carries.
        a[:4]=0
        a[1]=np.iinfo(np.uint64).max
        b[:4]=np.iinfo(np.uint64).max
        b[2]=0
        b[3]=2
        rows=sample(lib,a,b,h)
        for x,y,r in zip(a,b,rows):
            s=int.from_bytes(x.tobytes(),'little')
            v=int.from_bytes(y.tobytes(),'little')
            assert reference(s,v,h)==list(r)
            checked+=len(r)
    print('Python integer depth checks',checked,flush=True)


def main(trials,h,seed):
    assert 1<=h<=4096 and not (h&(h-1))
    with compile_local('history_sample') as lib:
        lib.sample.argtypes=[I,I,I,ptr,ptr,ptr,ptr,I]
        lib.sample.restype=ct.c_int
        test(lib,np.random.default_rng(65915))
        rng=np.random.default_rng(seed)
        parts=[]
        for i in range(0,trials,25000):
            size=(min(trials-i,25000),(h+63)//64)
            a=rng.bit_generator.random_raw(size)
            b=rng.bit_generator.random_raw(size)
            parts.append(sample(lib,a,b,h))
        stats=np.concatenate(parts).astype(float)
    print('Monte Carlo, formal maps, independent layer/value pairs',trials,'seed',seed)
    print('h positive h*p se(h*p) mean(P) mean(P^2)/h mean(P^3)/h^2 Pr(4P>=h | P>0) max')
    for j,y in enumerate(stats.T):
        k=1<<j
        surv=int(np.count_nonzero(y))
        p=surv/trials
        print(k,surv,*('%.6f'%value for value in [
            k*p,k*(p*(1-p)/trials)**0.5,y.mean(),(y*y).mean()/k,
            (y*y*y).mean()/k**2,(4*y>=k).sum()/max(1,surv)]),int(y.max()))
    print('Asymptotic reference 4, -, 1, 0.5, 0.375, exp(-1). No asymptotic assertion tested.')


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--trials',type=int,default=200000)
    a.add_argument('--h',type=int,default=512)
    a.add_argument('--seed',type=int,default=38205166)
    opts=a.parse_args()
    main(opts.trials,opts.h,opts.seed)
