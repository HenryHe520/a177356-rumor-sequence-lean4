"""Certify the one remaining candidate in the unit, third-block case.
The range is n <= limit. All square roots and rejections are exact."""
from math import isqrt
from sys import argv
from check_early_rational import W


def check(limit):
    target=1<<(2*limit-1)
    A=isqrt(target)
    assert A*A<=target<(A+1)*(A+1)
    data=A.to_bytes((limit+7)//8)
    mask=(1<<64)-1
    a=w=n=0
    for_bits=(8,16,24,32,48,64)
    hist=[0]*len(for_bits)
    possible=[]
    tiny=0
    for byte in data:
        for i in range(7,-1,-1):
            b=(byte>>i)&1
            if n==0 and not b:
                continue
            n+=1
            w=(2*(w+a))&mask
            a=(2*a+b)&mask
            h=a+1
            wh=(w+2*(h&-h)-2)&mask
            res=(h*(h-n+1)+wh-((1<<(2*n-1)) if n<=32 else 0))&mask
            if n<=1024:
                full=(A>>(limit-n))+1
                assert wh==W(full)&mask and h&mask==full&mask
                assert res==(full*(full-n+1)+W(full)-(1<<(2*n-1)))&mask
            if h<=n and n<32:
                tiny+=1
                continue
            if res&255:
                continue
            for j,s in enumerate(for_bits):
                if res&((1<<s)-1):
                    break
                hist[j]+=1
            else:
                full=(A>>(limit-n))+1
                assert full>n
                if full*(full-n+1)+W(full)==1<<(2*n-1):
                    possible.append(n)
    assert n==limit
    print("certified floor prefix by two exact squares, n =",limit)
    print("discarded by h <= n (small n):",tiny)
    print("survivors modulus 2^s",dict(zip(for_bits,hist)))
    print("actual solutions:",possible)
    return possible


if __name__=='__main__':
    check(int(argv[1]) if len(argv)>1 else 1000000)
