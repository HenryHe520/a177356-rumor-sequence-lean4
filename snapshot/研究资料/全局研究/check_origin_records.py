"""Full integer scans independent of the backwards formula and CLT."""
import ctypes as ct
import numpy as np
from route import compile_local

def scan(lib,N,H,ys):
    u=ct.c_uint32
    k=len(ys)
    a,b=[(u*(2*N+H+3))() for _ in range(2)]
    z=(u*(N*k))()
    out=(u*(N*k*(H+1)))()
    lib.origins.argtypes=[u,u,u]+[ct.POINTER(u)]*5
    lib.origins.restype=None
    lib.origins(N,H,k,(u*k)(*ys),a,b,z,out)
    tab=np.ctypeslib.as_array(out).reshape(N,k,H+1)
    assert np.all(tab[:,:,:-1]<=tab[:,:,1:])
    assert np.all(tab[:,:,-1]<np.arange(N,2*N)[:,None])
    return tab

def brute(N,H,ys,tab):
    checks=0
    for i in range(N,2*N):
        for t,y in enumerate(ys):
            z=y
            states=[]
            for start in range(1,i+1):
                x=set(range(1,start+1))
                for m in range(start+1,i+1):x={2*r%m for r in x}
                states.append(x)
            for j in range(H+1):
                if j:
                    z=2*z%(i+j)
                    states=[{2*r%(i+j) for r in x} for x in states]
                assert tab[i-N,t,j]==i-1-next(a for a,x in enumerate(states) if z in x)
                checks+=1
    print("all individual starting sets vs propagation",checks)

def compare(tab,N,h,ys):
    checks=0
    highest=2*h
    x=np.arange(1<<highest,dtype=np.int64)
    W=sum(i*(x&(1<<i)) for i in range(highest))
    for row,T in enumerate(range(N,2*N)):
        for t,y in enumerate(ys):
            z=y
            word=0
            zz=y
            valid=True
            for j in range(h+1):
                if j:zz=2*zz%(T+j)
                if not (zz>0 and T+j+2-zz>2**(2*h+1)):valid=False
            if not valid:continue
            for j in range(h+1):
                if j:
                    bit,z=divmod(2*z,T+j)
                    word=2*word+bit
                assert z>0 and T+j+2-z>2**(2*h+1)
                F=(T+j)*x-W
                assert (y<<j)==F[word]+z
                for d in range(h+1):
                    m=2**(j+d)
                    ok=np.any((F[:m]+z)%m==0)
                    assert ok==(tab[row,t,j]>=d)
                    if j:
                        opt=(x[:m]-word)%2!=0
                        new=np.any(((F[:m]+z)%m==0)&opt)
                        r=np.arange(1,T-d+1,dtype=np.int64)
                        for q in range(T-d+1,T+j):r=(2*r)%q
                        alt=np.any(((2*r)%(T+j)==z)&(r!=old))
                        assert new==alt
                        checks+=1
                    checks+=1
                old=z
    print("preimages and first meetings vs congruences",checks)

if __name__=='__main__':
    with compile_local("origins",("-march=native",)) as lib:
        ys=[1,2,3,7,10,16]
        brute(16,15,ys,scan(lib,16,15,ys))
        ys=[1,4,23,44,130]
        compare(scan(lib,512,3,ys),512,3,ys)
        print("n y H mean median max zero-proportion post-half-log mean")
        for n in [8,10,12,14,15]:
            N=1<<n
            ys=[1,3,N//3,N//4,N-1]
            H=3*n
            tab=scan(lib,N,H,ys)
            for i,y in enumerate(ys):
                f=tab[:,i,1:]>tab[:,i,:-1]
                ss=f.sum(axis=1)
                print(n,y,H,round(ss.mean(),5),np.median(ss),ss.max(),round((ss==0).mean(),6),
                  round(f[:,n//2:].sum(axis=1).mean(),5),flush=True)
    print("passed")
