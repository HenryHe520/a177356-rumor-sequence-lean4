"""Integer certificates for the three-window result, plus finite orbit diagnostics."""
import ctypes as ct
from collections import Counter
from fractions import Fraction
from math import log2
from route import compile_local
from check_colored_words import F

A=9909
M=65536

def certificate():
    start=[1]*(M//2)
    v=start[:]
    for n in range(1,67):
        t=v+v
        t[:A]=[0]*A
        t[M-A:]=[0]*A
        w=[a+b for a,b in zip(t[0::2],t[1::2])]
        if n==66:
            assert all(10000*y<=15153*x for x,y in zip(v,w))
            assert 15153**2750 < (10000**2750 << 1649)
            print('v65 support, min positive, max',sum(x!=0 for x in v),min(x for x in v if x),max(v))
            print('max v66/v65',max(Fraction(y,x) for y,x in zip(w,v) if x))
            print('rate < (3-1/550)/5 by integer powers. alpha, loss',log2(15153/10000),3-5*log2(15153/10000))
        v=w
    assert A*9>M+1 and 7*A>M+1 and A*6<M+1
    assert Fraction(1,8)+Fraction(1,100)<Fraction(A,M+1)
    print('target',Fraction(A,M+1),A/(M+1),flush=True)

def check_grid():
    # Check the exact grid argument with odd denominators, k arbitrary modulo q.
    grids=0
    for q in range(3,100,2):
        y=1
        while (1<<y)%q!=1: y+=1
        D=(1<<y)-1
        for p in range(1,q):
            if Fraction(p,q).denominator!=q: continue
            x=p*D//q
            # binary numerator of the periodic tail is x.
            # rho = F_y(x)/D + y*x/D^2 .
            rho=Fraction(F(y,x),D)+Fraction(y*x,D*D)
            z=-rho
            assert ((D*z+y*Fraction(p,q))%1)==0
            for k in range(q):
                b=(z-k*Fraction(p,q))%1
                for j in range(y*q):
                    if min(b,1-b)<=Fraction(1,9):break
                    b=2*b%1
                else: raise AssertionError((p,q,k))
                grids+=1
    print('grid checks',grids,flush=True)

def oracle(k,l):
    t=1<<k
    out=[]
    for r in range(1,t//2+2):
        z=r
        for i in range(2*k+l):
            m=t+i
            if (i<l or k<=i<k+l or 2*k<=i) and min(z,m+2-z)*(M+1)<=A*m+2*(M+1):
                break
            z=(2*z-1)%(m+1)+1
        else: out.append(r)
    return out

def scan():
    with compile_local("three_short_windows") as lib:
        U=ct.c_uint64
        f=lib.avoid
        f.argtypes=ct.c_int,ct.c_int,ct.POINTER(U)
        f.restype=U
        print('k  window_len  folded_starts  missed_all_three  first_miss',flush=True)
        for k in range(6,28):
            l=2*(k.bit_length()-1)
            a=U(0)
            n=f(k,l,ct.byref(a))
            if k<=15:
                ans=oracle(k,l)
                assert len(ans)==n and a.value==(ans[0] if ans else 0)
            print(k,l,(1<<(k-1))+1,n,a.value,flush=True)

if __name__=='__main__':
    certificate()
    check_grid()
    scan()
