from basin_history import *
from math import log2
p=ct.c_double
def pressure(lib,h,betas,steps=None):
    Q=1<<h
    if steps is None:steps=Q
    d=len(betas)
    tab=(p*((Q+1)*d))(*[2**(-beta*i) for beta in betas for i in range(Q+1)])
    a,b=[(p*(d*Q))() for _ in range(2)]
    W,mult,idx=[(u*Q)() for _ in range(3)]
    out=(p*(steps*d))()
    lib.pressure.argtypes=[u,u,u]+[ct.POINTER(u)]*3+[u]+[ct.POINTER(p)]*4
    lib.pressure.restype=None
    lib.pressure(h,0,steps,W,mult,idx,d,tab,a,b,out)
    return [(j/steps+sum(log2(x) for x in out[i::d])/steps) for i in range(d) for j in [h]]

if __name__=='__main__':
    beta=[.0625,.125,.25,.5,1,2,4,8,32]
    with compile_local("basin_history",("-march=native",)) as lib:
        for h in range(5,15):
            vals=pressure(lib,h,beta)
            print(h,*(round(y,5) for y in vals),'excess',max((.5-y)/b for y,b in zip(vals,beta)),flush=True)
