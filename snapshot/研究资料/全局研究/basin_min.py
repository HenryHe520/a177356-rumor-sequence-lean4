"""Costs over compatible, overlapping reverse windows. Arguments max_h periods."""
from route import compile_local
import ctypes as ct
from check_information import w, count
import sys

U32=ct.c_uint32
U64=ct.c_uint64

def brute(h,turns):
    # Independent de Bruijn DP with the actual word, not the terminal class.
    n=1<<h
    a=[0]*n
    lower=unique=maximum=0
    totals=[]
    for t in range(turns):
        for s in range(1,n+1):
            costs=[count(h,s,(w(x)-s*x)%n) for x in range(n)]
            if t==0:
                lower+=min(costs)
                unique+=min(costs)==1
                maximum=max(maximum,max(costs))
            a=[c+min(a[x//2],a[x//2+n//2]) for x,c in enumerate(costs)]
        totals.append(min(a))
    return [lower,unique,maximum]+totals

def main(H,turns):
    assert 1<=H<=19 and 1<=turns<=128
    with compile_local('basin_min') as lib:
        f=lib.minimum
        f.argtypes=[U32,U32,ct.POINTER(U32),ct.POINTER(U32)]+[ct.POINTER(U64)]*3
        f.restype=U64
        print('h period independent_min num_min1 max_overall one_period sums_over_periods normalized_last')
        for h in range(1,H+1):
            n=1<<h
            v=(U64*(turns+3))()
            x=f(h,turns,(U32*n)(),(U32*n)(),(U64*n)(),(U64*n)(),v)
            if h<=8: assert brute(h,turns)==list(v)
            assert v[0]<=v[3] and all(v[i]+v[j]<=v[i+j-2] for i in range(3,turns+3) for j in range(3,turns+5-i))
            print(h,n,*v,f'{x/(turns*n):.9f}',flush=True)
    print('Independent word-state exact checks through h =', min(H,8))
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 13,
         int(sys.argv[2]) if len(sys.argv)>2 else 3)
