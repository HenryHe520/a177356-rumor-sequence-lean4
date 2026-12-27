"""Count gaps at constant history depth and nested gaps before a merge."""
from check_window_law import U,V,B,Q,ct,compile_local,merge
import numpy as np
import sys


def main(k):
    with compile_local('check_window_law') as lib:
        lib.count_endpoints.argtypes=[U,ct.POINTER(V)]
        lib.new_merges.argtypes=[U,U,U,ct.POINTER(V),ct.POINTER(B),ct.POINTER(V),ct.POINTER(Q)]
        print("h, constant-depth gap maximum, gap/h^2, sum(cube of gaps)/N/h^2, P(no merge with gap g=1 even T), P*h^2")
        out=merge(lib,1,k-1,1)
        for h in range(3,k):
            n=1<<h
            arr=(V*n)()
            assert lib.count_endpoints(h,arr)==0
            good=np.flatnonzero(np.ctypeslib.as_array(arr)[::2])*2
            assert good[0]==0
            gaps=np.diff(good,append=n)
            p=out[4*h]/n
            if h<10:
                from check_grouped_law import W
                failed=0
                for T in range(0,n*2,2):
                    if not any(((T+i)*x-W(x)+(1<<i))%(2<<i)==0
                               for i in range(1,h+1,1) for x in range(1,2<<i,2)):
                        failed+=1
                assert out[4*h]==failed
            print(h,np.max(gaps),f'{np.max(gaps)/h**2:.5f}',f'{np.sum(gaps**3)/n/h**2:.5f}',f'{p:.7f}',f'{p*h*h:.5f}',flush=True)
            del gaps,good,arr


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 25)
