from math import gcd, lcm, prod
from route import compile_local, U
import ctypes as ct


def coprime_resets(n, a):
    # Two independent resets reduce the effective period.
    assert 2179 > n//2 and all(2179%k for k in range(2,47))
    assert gcd(a-1,lcm(*range(2180,a-1),*range(a,n+1))) == 1


def main():
    a,n=2184,2200
    coprime_resets(n,a)
    d=[gcd(i,lcm(*range(a,i),*range(i+1,n+1))) for i in range(a,n+1)]
    assert d==[2184,5,2,9,4,11,30,7,8,3,2,5,36,13,14,3,440]
    D=lcm(*d)
    assert D==360360
    assert d==[gcd(i,D) for i in range(a,n+1)]
    private=[i//g for i,g in enumerate(d,a)]
    assert prod(private)==lcm(*private)
    total=(a-1)*D*prod(private)
    assert total==lcm(*range(a-1,n+1)) < 1<<192
    print('common modulus',D,'shared parts',d,flush=True)
    print('private multiplicities',private,flush=True)
    print('effective period',total,'uniform count',total//n,flush=True)
    with compile_local('rumor_column',('-march=native',)) as lib:
        lib.col.argtypes=[ct.c_int,ct.POINTER(ct.c_uint)]
        lib.back.argtypes=[ct.c_int,ct.c_int,ct.POINTER(U)]
        lib.back.restype=lib.col.restype=None
        for b in [17,1,19]:
            assert gcd(b,D)==1
            f=(ct.c_uint*440)()
            lib.col(b,f)
            assert (5*sum(f)-total)%1000003==0
            print('b',b,'distinct counts modulo 1000003',len(set(f)),flush=True)
            for z in [0,1]:
                out=(U*3)()
                lib.back(b,z,out)
                value=sum(w<<(64*i) for i,w in enumerate(out))
                assert value%1000003==f[z]
                assert value!=total//n
                print('target',z,'count',value,'error',value-total//n,'mod',f[z],flush=True)


if __name__=='__main__':
    main()
