"""Check first arrivals for four complementary pairs before the verified center layer."""
import ctypes as ct
from route import compile_local,U
from check_fold_orientations import START,from_record,run8
from check_fold_candidates import T

def main():
    with compile_local('fold_orientations',('-march=native',)) as lib:
        lib.eight.argtypes=[U,U,ct.c_void_p,ct.c_void_p]
        lib.eight.restype=U
        js=(3,5,9,10)
        vals=[v for j in js for v in (1<<j,T+2-(1<<j))]
        try:
            x,e,z=run8(lib,T,START,vals,log=True)
        except InterruptedError:
            print('stopped by flag',flush=True)
            return
        lanes=[-1 if not a else from_record().index(a) for a in x]
        assert lanes[::2]==[4,3,6,1]
        print('lanes',lanes,flush=True)
        for i,j in enumerate(js):
            first=next((row for row in e if row[1]//2==i),None)
            print('pair',j, 'upper start',T+1-j, 'first',first,'lanes',lanes[2*i:2*i+2],flush=True)

if __name__=='__main__':main()
