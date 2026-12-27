"""Check the exact positive recurrence and compare the spacing regimes."""
from route import compile_local
import ctypes as ct
from math import log,log2,sqrt,floor,pi
import numpy as np
from check_compressed_power import speed,weight,val

U=ct.c_uint32
Q=ct.c_uint64

def run(lib,n):
    a=1
    J=0
    b=0.0
    rho=float(speed(n))
    while b+log2(a+(J+1)*n)-rho*(J+1)<=n-16:
        b+=log2(a+(J+1)*n)
        J+=1
    cap=(2*n+512)//32
    work=(U*cap)()
    mant=(Q*(J+1))()
    top=(U*(J+1))()
    low=(U*(J+1))()
    assert lib.evolve(n,a,J,cap,work,mant,top,low)==0
    assert all(low[i]+5>=rho*i for i in range(J+1))
    if n<=4103:
        y=1
        for i in range(J+1):
            b=y.bit_length()-1
            assert val(y)==low[i] and b==top[i] and (y<<63)>>b==mant[i]
            if i<J:y=(a+(i+1)*n)*y-weight(y)+(2<<low[i])
        assert sum(int(x)<<(32*j) for j,x in enumerate(work))==y
    mu=np.log2(np.array(mant,dtype=float)/2.**63)
    k=np.arange((J+3)//4,3*J//4+1)
    windows=[]
    for j in range(J+1):
        digits=top[j]-low[j]
        windows.append(None if digits<3 else ((mant[j]>>60)&7) - (1 if digits==3 else 0))
    forbidden=sum(windows[j:j+3]==[0,0,4] for j in k if j+2<=J)
    pairs={(windows[j],windows[j+1]) for j in k if j+1<=J}
    npairs=sum((a,b) in pairs for a in range(8) for b in range(8))
    print(f"n={n} J={J} max v={max(low)}, 3-bit pairs={npairs}/64, triples 000 000 100={forbidden}",flush=True)
    if J<64:return
    i=np.arange((J+3)//4,J//2)
    for h in sorted(set([1,round(sqrt(J)/3),round(sqrt(J)),min(round(J**0.75),J//4)])):
        z=mu[i+2*h]-2*mu[i+h]+mu[i]
        model=h*h/(i*log(2))
        mean=lambda x: np.mean(np.exp(2j*pi*x))
        dist=np.max(abs((z-model+.5)%1-.5))
        print(f"   h={h:5} |Fourier|={abs(mean(z)):.6f} model={abs(mean(model)):.6f} max circular error={dist:.6g}")
if __name__=="__main__":
    with compile_local('check_leading_phases') as lib:
        lib.evolve.argtypes=[U]*4+[ct.POINTER(U),ct.POINTER(Q),ct.POINTER(U),ct.POINTER(U)]
        lib.evolve.restype=ct.c_int
        for n in [1024,1027,4097,4099,4101,4103,32771,131075,524291]:
            run(lib,n)
