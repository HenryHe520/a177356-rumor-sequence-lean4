"""Check the order-29 character of the exact column counts."""
from math import prod, gcd, isqrt, lcm
from route import compile_local
import ctypes as ct

l=160018722
n=l+30
p=l-5
d=[gcd(i,lcm(*range(l,i),*range(i+1,n+1))) for i in range(l,n+1)]
assert p*2>n and all(p%j for j in range(2,isqrt(p)+1))
assert gcd(l-1,lcm(*range(p+1,l-1),*range(l,n+1)))==1
assert d==[5814,29,4,75,14,11,552,13,10,9,4,7,6,5,16,3,22,17,
           1260,19,26,3,8,5,6,7,4,99,50,23,1392]
common=lcm(*d)
assert common==277200*13*17*19*23*29
assert [gcd(x,common) for x in range(l,n+1)]==d
assert lcm(*range(l,n+1))==common*prod(j//u for j,u in enumerate(d,l))
assert lcm(*d[2:7])==1062600 and lcm(*d[21:29])==138600
assert lcm(*d[8:17],18,d[18],2)==277200//5
print('d',d,'common',common,flush=True)
with compile_local('binary_column',('-march=native',)) as lib:
    lib.character.argtypes=[ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p]
    lib.character.restype=ct.c_int
    left=(ct.c_ubyte*(1062600*13))()
    check=(ct.c_int*10)()
    for prime,root in [(59,4),(233,23)]:
        assert all(prime%j for j in range(2,isqrt(prime)+1))
        assert 1<root<prime and pow(root,29,prime)==1
        ans=lib.character(prime,root,left,check)
        assert ans>0 and ans==check[9]*(n//d[-1])%prime
        print(prime,root,'character',ans,'partial sums',list(check),flush=True)
