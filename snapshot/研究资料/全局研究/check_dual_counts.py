from route import compile_local
import ctypes as ct
from check_unpaired import descend
import sys
from math import log2

def counts(H):
    u=ct.c_uint32
    with compile_local('dual_counts',('-march=native',)) as lib:
        lib.counts.argtypes=[u]+[ct.POINTER(u)]*3
        lib.counts.restype=None
        a,b=[(u*(H//32+12))() for _ in range(2)]
        c=(u*(H+1))()
        lib.counts(H,a,b,c)
    v={0}
    for h in range(3,min(H,1024)+1):
        assert c[h]==len(v)
        if 5<=h<=128:
            assert c[h]==sum(descend(h,j)[1]==3 for j in range(1,h-1))
        v={(x+i)//2 for x in v for i in (0,h) if (x+i)%2==0}
    return c

def stats(H):
    c=counts(H)
    print('h-range, argmin, min, median, max, mean, min ratio, median ratio, max ratio')
    n=4
    while n<=H:
        r=range(n,min(2*n,H+1))
        a=min(r,key=c.__getitem__)
        t=sorted(map(c.__getitem__,r))
        f=sorted(c[h]/h for h in r)
        print(n,r.stop-1,a,t[0],t[len(t)//2],t[-1],round(sum(t)/len(t),2),round(f[0],7),round(f[len(f)//2],7),round(f[-1],7))
        n*=2

if __name__=='__main__':stats(int(sys.argv[1]) if len(sys.argv)>1 else 524287)
