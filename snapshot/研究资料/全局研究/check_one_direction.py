"""Count ordinary terminal values that lack their complement in short windows."""
import numpy as np
from collections import Counter
from pathlib import Path
import ctypes as ct
from route import compile_local

def ordinary(t,h):
    b=Counter()
    for z in range(1,t+1):
        for i in range(t+1,t+h+1):
            z=(2*z)%i
        if z:b[z]+=1
    return {z:c for z,c in b.items() if t+h+2-z not in b}

def columns(h,small=False):
    n=1<<h
    births=[np.ones(n,dtype=np.int32)]+[np.zeros(n,dtype=np.int32) for _ in range(h)]
    hit=[np.zeros(n,dtype=bool) for _ in range(h+1)]
    for j in range(1,h+1):
        d=1<<j;mask=d-1
        u=np.arange(1,d,2,dtype=np.int64)
        inv=u.copy()
        for _ in range(5):inv=inv*(2-inv*u)&mask
        assert np.all(u*inv&mask==1)
        W=sum(i*(u&(1<<i)) for i in range(j))
        def solve(y):
            x=((W-y)*inv-j)&mask
            return np.bincount(x,minlength=d).astype(np.int32)
        for g in range(j+1):
            c=solve(1<<(j-g))
            if g==j or g==j-1:
                births[g].reshape(-1,d)[:]+=c
                if g==j-1:assert np.array_equal(c,solve(0))
                if g==j and j>=2:assert not np.any(c%2)
            else:
                hit[g].reshape(-1,d)[:]|=c>0
    data=np.array(births)
    data[np.array(hit)]=0
    if small:
        for s in range(n):
            t=16*n+s
            got={1<<(h-g):int(data[g,s]) for g in range(h+1) if data[g,s]}
            assert ordinary(t,h)==got
    count=np.count_nonzero(data)
    mass=int(data.sum())
    print("cycle",h,"layers",n,"single",count,"roots",mass,"mean",round(count/n,7),
          "roots/H",round(mass/(n*h),7),"start0",np.count_nonzero(data[0]),flush=True)
    return data

def compare(lib):
    V=ct.c_void_p
    lib.single.argtypes=[ct.c_uint,ct.c_uint64,V,V]
    lib.single.restype=ct.c_int
    rng=np.random.Generator(np.random.PCG64(235))
    flag=Path(__file__).with_name("pause_replay.flag")
    def answers(h,inputs):
        A=np.zeros((len(inputs),h+1),np.int32)
        for base in range(0,len(A),4096):
            if flag.exists():raise InterruptedError()
            z=inputs[base:base+4096]
            ret=lib.single(h,len(z),z.ctypes.data,A[base:].ctypes.data)
            assert ret==1,(h,base,ret)
        return A.T
    for h in range(1,20):
        data=columns(h,h<=8)
        idx=np.arange(1<<h,dtype=np.uint64)
        if h>13:idx=rng.choice(idx,8192,replace=False)
        inp=np.zeros((len(idx),2),np.uint64);inp[:,0]=idx
        assert np.array_equal(answers(h,inp),data[:,idx])
        if h==19:
            with Path("one_direction.tsv").open("w",encoding="ascii",newline="\n") as f:
                print("g","layers","roots",sep="\t",file=f)
                for g,r in enumerate(data):
                    print(g,np.count_nonzero(r),int(r.sum()),sep="\t",file=f)
        del data
    for h,n in [(32,32768),(64,32768),(96,16384),(122,16384)]:
        inp=rng.bit_generator.random_raw((n,2))
        d=answers(h,inp)
        a=np.count_nonzero(d,axis=0)
        m=d.sum(axis=0)/h
        cut=[0,h//4,h//2,3*h//4,h+1]
        print("sample",h,n,"mean",round(a.mean(),7),"se",round(a.std()/n**.5,7),
              "roots/H",round(m.mean(),7),"se",round(m.std()/n**.5,7),
              "quarters",[round(np.count_nonzero(d[r:s])/n,6) for r,s in zip(cut,cut[1:])],flush=True)
    print("OK")
if __name__=="__main__":
    with compile_local("one_direction",("-march=native",)) as lib:
        try:compare(lib)
        except InterruptedError:print("stopped by flag")
