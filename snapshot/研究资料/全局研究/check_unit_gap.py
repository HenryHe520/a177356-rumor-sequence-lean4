"""Unit starts, exact over all T even mod 2^(h+1), then independent random T."""
from route import compile_local
import ctypes as ct
import sys

W = ct.c_uint64
I = ct.c_int

def direct():
    for j in range(2,13,2):
        d=1<<(j+1)
        ws=[sum(i<<i for i in range(x.bit_length()) if x>>i&1) for x in range(d)]
        want=[0]*16
        for t in range(0,d,2):
            f=[((t+j)*x-w)%d for x,w in enumerate(ws)]
            if d//2 in f:continue
            m=f.count(0)//2
            want[0]+=1
            want[1]+=m
            want[2]+=m==2
            want[5]=max(want[5],m)
            want[6+(t//2)%8]+=1
        yield j,want

def sample(lib,h,count,all_t=False,seed=250055):
    f=lib.units
    f.argtypes=I,W,W,I,ct.POINTER(W)
    f.restype=I
    a=(W*((h+1)*16))()
    assert f(h,count,seed,int(all_t),a)==0
    return [list(a[16*j:16*j+16]) for j in range(h+1)]

if __name__=='__main__':
    count=2**(int(sys.argv[1]) if len(sys.argv)>1 else 20)
    with compile_local('unit_gap',('-march=native',)) as lib:
        for j,w in direct():
            a=sample(lib,j,1<<j,True)[j]
            for i in [0,1,2,5,*range(6,14)]:assert a[i]==w[i],(j,a,w)
        print("checked all even residues down to h=12 against full table",flush=True)
        for h,n in ((22,1<<22),(254,count)):
            y=sample(lib,h,n,h==22)
            print("even T", "exhaustive" if h==22 else "sampled", n)
            print("h hits (h+1)^2*unconditional_P mean_mass share_mass2 share_last_le8 share_late max_mass bins_Tmod16")
            for j in range(2,h+1,2):
                if h>22 and j not in (16,22,32,48,64,96,128,192,254):continue
                a=y[j]
                b=max(1,a[0])
                print(j,a[0],round((j+1)**2*a[0]/n/2,4),
                      *[round(x/b,4) for x in a[1:5]],a[5],*a[6:14],flush=True)
