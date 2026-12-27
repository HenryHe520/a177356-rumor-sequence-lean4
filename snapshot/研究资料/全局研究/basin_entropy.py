"""Numerical language pressure over exact min-cost sets. No rigorous rounding."""
from route import compile_local
import ctypes as ct
from math import log2,fsum
import sys
U,F,L=ct.c_uint32,ct.c_double,ct.c_uint64

def run(H,cycles,mode,all_levels):
    with compile_local("basin_entropy",("-march=native",)) as lib:
        f=lib.language
        f.argtypes=[U]*4+[ct.POINTER(U)]*3+[ct.POINTER(F)]*3+[ct.POINTER(L)]
        f.restype=ct.c_int
        stats=(L*(4+(2<<H)))()
        print("cycles",cycles,"tilt",mode,"all_levels",all_levels,flush=True)
        for h in range(1,H+1):
            p=1<<h
            a=(F*(cycles*p))()
            result=f(h,cycles,mode,all_levels,(U*p)(),(U*p)(),(U*p)(),(F*p)(),(F*p)(),a,stats)
            if result:
                print("no path at h",h,-result)
                break
            print(h,stats[0]/p,*(round(fsum(log2(z) for z in a[k*p:(k+1)*p])/p,11) for k in range(cycles)),flush=True)
if __name__=="__main__":
    run(*map(int,sys.argv[1:]))
