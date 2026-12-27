"""Dyadic covering by the extinction time of all seeds at the right endpoint."""
from pathlib import Path
import ctypes as c
import sys
from math import isqrt

U=c.c_ulonglong
lib=c.CDLL(str(Path(__file__).resolve().with_name('cohort.dll')))
sweep=lib.sweep
sweep.argtypes=[U,U,U,*([c.POINTER(U)]*4),U]
sweep.restype=U

def scan(s,lo,end):
    assert 1<=s<lo<=end<2**62
    n=U()
    hits=(U*4096)()
    result=sweep(s,lo,end,(U*s)(),(U*(2*s+1))(),hits,c.byref(n),len(hits))
    assert result!=0
    return result,list(hits[:n.value])

def check(first,last):
    print('max_start min_layer max_layer extinction_or_end_plus_one possible_units',flush=True)
    total=[]
    for i in range(first,last+1):
        s=1<<i
        lo=(s//2+1)**2
        end=(s+1)**2-1
        death,hits=scan(s,lo,end)
        print(s,lo,end,death,hits,flush=True)
        for u in hits:
            a=isqrt(u)
            exact=scan(a,u,u)[1]
            if exact:
                print('sqrt history',u,a,flush=True)
                total.append(u)
    print('exact sqrt unit layers in range:',total,flush=True)
if __name__=='__main__':
    check(int(sys.argv[1]),int(sys.argv[2]))
