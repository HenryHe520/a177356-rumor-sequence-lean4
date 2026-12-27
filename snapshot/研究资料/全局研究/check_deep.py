"""Bounded, certified search of j>=2 in the P=q=y=1 criterion."""
from math import factorial, ceil, floor
from fractions import Fraction as F
from sys import argv
from random import Random
import ctypes as ct
from route import compile_local
from check_early_rational import W


def prefix(j,r,N):
    d=factorial(j)
    n=min(N,40)
    # integer bisection for the initial approximation
    l,h=0,2<<n
    v=1<<(j*n+r)
    while l+1<h:
        x=(l+h)//2
        if d*x**j<=v:l=x
        else:h=x
    # rescale with Newton's formula for an inverse j-th root
    while n<N:
        b=min(N,2*n-14)
        t=j*n+r
        z=l*(((j+1)<<t)-d*l**j)
        l=(z>>(t+n-b))//j
        n=b
    v=1<<(j*N+r)
    if d*(l+1)**j<=v:l+=1
    assert d*l**j<=v<d*(l+1)**j
    return l


def offsets(j,r):
    # t_i=floor(log2(X_i)), by exact integer inequalities
    t=[]
    for i in range(j):
        a=(factorial(j)//factorial(j-i))**j<< (r*i)
        b=factorial(j)**i
        z=a.bit_length()-b.bit_length()
        if (a<<max(0,-z))<(b<<max(0,z)):z-=1
        t.append(z)
    L=sum(F(t[i]-2-r,j*(j-i)) for i in range(j))
    U=sum(F(t[i]+1-r,j*(j-i)) for i in range(j))
    return ceil(-U),floor(F(5,4)-L)


def bigW(x):
    w=0
    i=1
    m=1<<(max(1,x.bit_length())-1).bit_length()
    top=(1<<m)-1
    while i<m:
        mask=(top//((1<<i)+1))<<i
        w+=(x&mask)*i
        i*=2
    return w


def full(k,j,c):
    a=1
    for i in range(j):
        a=((j-i)*k-c)*a+bigW(a)
    return a


def small(j):
    hits=[]
    for c in range(32*j):
        # strict increase in k>c, and no solution for k>c+2^32.
        l,h=c,c+(1<<32)+1
        while l+1<h:
            m=(l+h)//2
            if full(m,j,c)<1<<c:l=m
            else:h=m
        if full(h,j,c)==1<<c:hits.append((h,c))
    return hits


def configure(lib):
    I,U=ct.c_int,ct.c_uint64
    lib.block.argtypes=[U,I,U]
    lib.block.restype=U
    lib.test.argtypes=[ct.c_char_p,I,I,I,I,I,U,ct.POINTER(I),ct.POINTER(U)]
    lib.test.restype=U
    rng=Random(177356)
    mask=(1<<64)-1
    for _ in range(2000):
        j=rng.randrange(2,21)
        c=rng.randrange(2**33)
        k=rng.randrange(c+1,2**65)
        x=rng.getrandbits(rng.randrange(300))
        assert W(x)==bigW(x)
        assert lib.block(k&mask,j,c)==full(k,j,c)&mask


def sweep(lib,j,N):
    assert 2<=j<=20 and N>=32
    D=j*((4*j-1).bit_length()+1)+2
    assert 4*D*D*j*4 < (1<<32)
    hits=small(j)
    hist=(ct.c_uint64*2)()
    count=survived=0
    for r in range(j):
        root=prefix(j,r,N)
        lo,hi=offsets(j,r)
        count+=(N-31)*(hi-lo+1)
        cap=1000
        while True:
            out=(ct.c_int*(2*cap))()
            n=lib.test(root.to_bytes((N+9)//8,"little"),N,j,r,lo,hi,cap,out,hist)
            assert n<=cap,(j,r,n)
            break
        survived+=n
        for i in range(n):
            d,u=out[2*i],out[2*i+1]
            k=(root>>(N-d))+d+u
            c=j*d+r
            v=full(k,j,c)
            assert v%(1<<64)==0
            if v==1<<c:hits.append((k,c))
    print("j",j,"large candidates",count,"mod16/32/64 counts",*hist,survived,
          "all hits (k,c)",hits,flush=True)


if __name__=='__main__':
    J,N=map(int,argv[1:3])
    print("j=2..",J,"n=0..",N,"c=jn+r; all roots certified by integer powers")
    with compile_local('check_deep') as lib:
        configure(lib)
        for j in range(2,J+1):sweep(lib,j,N)
