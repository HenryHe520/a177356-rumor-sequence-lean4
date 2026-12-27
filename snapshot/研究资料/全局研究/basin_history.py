from route import compile_local
import ctypes as ct

u=ct.c_uint32
l=ct.c_uint64

def solve(lib,h,phase=0,steps=None,fun=lambda x:x):
    Q=1<<h
    if steps is None: steps=Q
    tab=(l*(Q+1))(*[fun(i) for i in range(Q+1)])
    a,b,W,mult,idx=[(u*Q)() for _ in range(5)]
    out=(l*4)()
    lib.basin.argtypes=[u,u,u]+[ct.POINTER(u)]*3+[ct.POINTER(l),ct.POINTER(u),ct.POINTER(u),ct.POINTER(l)]
    lib.basin.restype=None
    assert max(tab)*steps<1<<32
    lib.basin(h,phase,steps,W,mult,idx,tab,a,b,out)
    return tuple(out)

if __name__=='__main__':
    with compile_local("basin_history",("-march=native",)) as lib:
        for h in range(1,16):
            tot,ind,raw,high=solve(lib,h)
            print(h,tot,ind,tot/(1<<h),ind/(1<<h),high,flush=True)
