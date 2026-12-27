from route import compile_local, U, here
from math import isqrt
import ctypes as ct
import sys


def run(lib,b,last,span):
    top = isqrt(last)
    test = bytearray([1])*(top+1)
    ps = []
    for j in range(2,top+1):
        if test[j]:
            ps.append(j)
            for k in range(j*j,top+1,j):
                test[k] = 0
    ls = (ct.c_uint*len(ps))(*ps)
    out = (U*7)()
    block = 1<<18
    for lo in range(2,last+1,block):
        if (here/'pause_columns.flag').exists():
            print('paused at',lo,flush=True)
            return
        hi = min(lo+block,last+1)
        lib.segment(lo,hi,last,span,b,(ct.c_uint16*(block+span))(),
                    (ct.c_ubyte*block)(),ls,len(ps),out)
        if (lo-2) and (lo-2)%(1<<29)==0:
            print('through',hi-1,'candidates',out[6],flush=True)
    prev,gap,ge,pi,left,right,cnt=out
    print('b',b,'range',2,last,'prime count',pi,'last prime',prev,'max gap',gap,
          'first at',ge-gap,ge,'span',span,'admissible starts',cnt,'first pair',left,right,
          flush=True)
    assert max(gap,last-prev) <= span
    if b==1:
        assert (left,right)==(2184,2200)


if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 1<<24
    assert 2200<=n<=1<<32
    with compile_local('column_segment') as lib:
        lib.segment.argtypes = [U,U,U,ct.c_uint,ct.c_uint,ct.c_void_p,ct.c_void_p,
                                ct.c_void_p,ct.c_uint,ct.c_void_p]
        lib.segment.restype = None
        run(lib,1,10000,512)
        run(lib,2,n,512)
