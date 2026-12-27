"""Finite checks of the window and first-merge laws, not proofs of limits."""
import ctypes as ct
import sys
from math import exp,log
from route import compile_local
U,V,B,Q=ct.c_uint32,ct.c_uint16,ct.c_uint8,ct.c_uint64


def real(T,g,h,y):
    levels=set()
    b=0
    for k in range(1,T-g+1):
        v=k
        for m in range(T-g+1,T+1):
            v=2*v%m
        if v==y:
            continue
        for j in range(1,h+1):
            v=2*v%(T+j)
            if v==y<<j:
                levels.add(j)
                b+=1
                break
    return b,len(levels)


def merge(lib,g,h,y,check=False):
    n=1<<(h+g)
    arr=(V*n)()
    pts=(B*n)()
    hist=(V*n)()
    out=(Q*(4*h+4))()
    assert lib.new_merges(g,h,y,arr,pts,hist,out)==0
    if check:
        bound=((2*(2**h)*(y+(1<<g))+n-1)//n)*n
        for i in range(n):
            assert (arr[i],pts[i])==real(bound+i,g,h,y),(g,h,y,i)
        return sum(bound+i-g for i in range(n))
    return out


def main(power):
    with compile_local('check_window_law') as lib:
        lib.count_endpoints.argtypes=[U,ct.POINTER(V)]
        lib.cyclic_windows.argtypes=[U,ct.POINTER(V),ct.POINTER(Q)]
        lib.cyclic_windows.restype=None
        lib.new_merges.argtypes=[U,U,U,ct.POINTER(V),ct.POINTER(B),ct.POINTER(V),ct.POINTER(Q)]
        count=sum(merge(lib,g,h,y,True) for g in range(5) for h in range(1,8-g) for y in (1,2,3,5))
        print('different real earlier initial values checked',count)
        print('h P(empty0) P(empty1) P(both empty) mean0 mean1 covariance variance0 variance1')
        for h in range(6,power+1,2):
            n=1<<h
            arr=(V*n)()
            assert lib.count_endpoints(h,arr)==0
            out=(Q*8)()
            lib.cyclic_windows(h,arr,out)
            if h<=12:
                r=[0]*8
                for i in range(n):
                    a,b=[sum((i+j)%2==p and bool(arr[(i+j)%n]) for j in range(h)) for p in range(2)]
                    for l,z in enumerate([a==0,b==0,a+b==0,a,b,a*b,a*a,b*b]):
                        r[l]+=z
                assert list(out)==r
            f=[k/n for k in out]
            print(h,*[f'{z:.7f}' for z in f[:5]+[f[5]-f[3]*f[4],f[6]-f[3]**2,f[7]-f[4]**2]],flush=True)
            del arr
        print('limit',exp(-2),exp(-1),exp(-3),2,1,0,2,1)
        print('unit start: g=h P(no merge) even T, odd T, expected number of distinct merge layers')
        for g in range(2,power//2+1):
            out=merge(lib,g,g,1)
            n=1<<(2*g)
            print(g,*[f'{v:.8f}' for v in (2*out[4*g]/n,2*out[4*g+1]/n,out[4*g+3]/n)],flush=True)
        print('limits',.25,.25,2*log(2))
        print('g with list of (depth h, no-merge odd T count, number of odd T) for y=1')
        for g in range(1,8):
            h=power-2-g
            out=merge(lib,g,h,1)
            print(g,[(j,out[4*j+1],1<<(j+g-1)) for j in sorted(set([1,2,4,8,12,h])) if j<=h],flush=True)


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 24)
