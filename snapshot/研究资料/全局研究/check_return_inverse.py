"""Test the real inversion at exact integer iterates with bounded terminal defect.
The tested inputs are not asserted to be return events.
"""
from math import log2,lgamma,log,e
from random import Random
from sympy import symbols,exp,hessian,diff,factor
from construct_window_controls import weight

def check():
    x,z,p,q=symbols('x z p q')
    f=exp(z/x)/x
    H=hessian(p*diff(f,x)+q*diff(f,z),(x,z))
    D=factor(H.subs({x:1,z:0}).det())
    print('determinant at (1,0)',D)
    assert (D+3*((q-2*p)**2+2*p*p)).expand()==0

def masks(bits):
    l=1<<(bits-1).bit_length()
    ones=(1<<l)-1
    return [ones//((1<<d)+1)<<d for d in (1<<i for i in range(l.bit_length()-1))]

def W(x,ma):
    assert x.bit_length()<=1<<len(ma)
    return sum((x&m)<<i for i,m in enumerate(ma))

def test():
    rng=Random(1773561)
    print('j samples largest |log2(A_j)-c| largest inverse error largest normalized inverse error')
    for j in (1,2,4,8,16,32,64,128,256,512,1024,2048):
        k=96 if j<=128 else 24 if j<=512 else 8
        N=max(2**12,round(j**(5/3))+2)
        L=lgamma(j+1)/log(2)
        ma=masks(4096+int(4*j*log2(N)))
        for i in range(10):
            x=rng.getrandbits(555)
            assert W(x,ma)==weight(x)
        err=[]
        for _ in range(k):
            n=rng.randrange(N,2*N)
            y=rng.getrandbits(rng.randint(0,515))+1
            c=round(log2(y)+L+j*log2(n-log2(n*j)+2*log2(e)))
            assert c<n
            A=y
            for i in range(j):
                A=((j-i)*n-c)*A+W(A,ma)
            kap=log2(A)-c
            a=log2(A)-log2(y)
            ans=2**((a-L)/j)+a/j-log2(e)
            E=abs(n-ans)
            err.append((abs(kap),E,E/(log2(2*j)**2/j+log2(N)**2/N)))
        v=[max(t) for t in zip(*err)]
        print(j,k,*['%.8g'%t for t in v])
        assert v[0]<=3 and v[2]<10

if __name__=='__main__':
    check()
    test()
