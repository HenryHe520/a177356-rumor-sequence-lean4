"""For a single layer, count origins across a whole residue class."""
from check_local_shift import back,forward
from random import Random
import numpy as np
import ctypes as ct
from route import compile_local

def cycle(m,g):
    # F_m(x) by adding bits; return P_{m,g}(-y)
    u=1<<g
    v=np.zeros(u,dtype=np.int32)
    for j in range(g):
        mask=u-1
        v[1<<j:2<<j]=(v[:1<<j]-(((m-j)<<j)&mask))&mask
    return np.bincount(v,minlength=u)

def row(m,h,g):
    U=back(m,0,h)
    assert 0 in U and len(U)==len(set(U))
    U.remove(0)
    P=cycle(m,g)
    D=np.zeros(len(P),dtype=np.int32)
    for v in U:
        D+=np.roll(P,-(v%len(D)))
    assert D.sum()==len(U)*len(P)
    return len(U),D

def check(m,h,g):
    a,D=row(m,h,g)
    for y,count in enumerate(D):
        z=forward(m,y,h,False)[0]
        assert z==y<<h
        assert len(back(m-g,z,h+g))-len(back(m-g,y,g))==count
        u=back(m,y<<h,h)
        assert sorted(u)==sorted(x+y for x in back(m,0,h))
    for d in range(g+1):
        v,W=row(m,h,d)
        assert v==a
        assert (D.reshape((-1,1<<d)).sum(0)==(1<<(g-d))*W).all()

def compare(masses,est,tag):
    b=np.asarray(masses)[:,None]
    pred=np.exp(-b*np.array([.8,12/7,4])[None,:])
    rm=np.sqrt(((np.asarray(est)-pred)**2).mean(0))
    print(tag,'mean predicted',np.round(pred.mean(0),5).tolist(),'mean observed',
          np.round(np.mean(est,axis=0),5).tolist(),'RMSE',np.round(rm,5).tolist(),flush=True)

def exact(h,rng,samples):
    N=1<<(3*h)
    masses=[]
    est=[]
    for i in range(samples):
        m=N+rng.randrange(N)
        a,D=row(m,h,h)
        masses.append(a/h)
        est.append([np.exp(-D/h).mean(),np.exp(-3.*D/h).mean(),(D==0).mean()])
    compare(masses,est,'full h='+str(h)+' sample='+str(samples))

def big(lib,h,rng,samples,nt):
    # Sample target values independently with replacement, shared layer.
    N=1<<(3*h)
    layers=[N+rng.randrange(N) for _ in range(samples)]
    w=(3*h+63)//64+1
    def pack(arr):
        return np.array([[(a>>(64*j))%(1<<64) for j in range(w)] for a in arr],np.uint64)
    C=getattr(lib,'run'+str(h))
    u=ct.c_uint32
    a=np.ctypeslib.ndpointer(np.uint64,flags='C_CONTIGUOUS')
    b=np.ctypeslib.ndpointer(np.uint32,flags='C_CONTIGUOUS')
    C.argtypes=[u,u,u,a,a,u,b,b]
    C.restype=None
    L=pack(layers)
    mat=[]
    for t in range(nt//16):
        ys=pack([rng.randrange(1<<h) for _ in range(16)])
        out=np.full((samples,16),2**32-1,np.uint32)
        merges=np.zeros((16,16),np.uint32)
        C(h,samples,16,L,ys,8192,out,merges)
        assert out.max()<2**32-1 and not merges.any()
        mat.append(out)
    a=np.array([len(back(m,0,h))-1 for m in layers])/h
    D=np.concatenate(mat,axis=1).astype(float)
    est=np.stack([np.exp(-D/h).mean(1),np.exp(-3*D/h).mean(1),(D==0).mean(1)],axis=1)
    compare(a,est,'sampled h=%d layers=%d targets=%d'%(h,samples,nt))
    if h==128:
        lo=0
        for hi in [.125,.25,.5,.75,1.,100.]:
            sub=(lo<=a)&(a<hi)
            if sub.any():
                print('interval',lo,hi,'count',int(sub.sum()),'predicted empty',round(np.exp(-4*a[sub]).mean(),6),
                     'observed',round(est[sub,2].mean(),6),flush=True)
            lo=hi

def run():
    rng=Random(17735624)
    tests=0
    for h in range(4,10):
        N=1<<(3*h)
        for g in range(1,h+1):
            for i in range(12):
                check(N+rng.randrange(N),h,g)
                tests+=1<<g
    print('exact target checks',tests,flush=True)
    for h,n in [(8,2000),(12,1800),(16,1000),(20,160)]:
        exact(h,rng,n)
    with compile_local('earlier_basin',('-march=native',)) as lib:
        for h,n,k in [(32,1000,128),(64,800,128),(128,700,192)]:
            big(lib,h,rng,n,k)

if __name__=='__main__':run()
