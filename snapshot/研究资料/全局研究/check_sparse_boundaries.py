"""Test sparse exponents, including exact and displaced relations."""
from check_rational_boundaries import trial,compile_local,ct,U

def cases(n):
    return [
        ("half",1<<(n//2)),
        ("thirds",-(1<<(2*n//3))+(1<<(n//3))),
        ("shifted",5*(1<<(2*n//3-2))-3*(1<<(n//3+1))-n),
        ("three",-(1<<(5*n//7))+7*(1<<(3*n//7))+(1<<(n//5))+1),
        ("close",(1<<(n//2))+3*(1<<(n//2+n.bit_length()))+n*n),
    ]

if __name__=='__main__':
    with compile_local('boundary_counts') as lib:
        lib.at_layer.argtypes=[ct.c_uint,U,U,ct.c_uint,U,ct.c_int,U,ct.POINTER(U),ct.POINTER(U)]
        lib.at_layer.restype=None
        for n in (12,18,60):
            for name,a in cases(n):
                print('case',name,'S',(1<<n)+a,flush=True)
                trial(lib,n,a,1,1,B=5,limit=(500000 if n==60 else 0),check=n==12)
