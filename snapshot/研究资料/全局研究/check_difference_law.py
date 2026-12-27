"""Exact finite checks; double precision for the exploratory table only."""
from collections import Counter
from math import log2, sqrt
from check_energy import advance, stats
import numpy as np
import sys


def weight(u):
    return sum(i << i for i in range(u.bit_length()) if u >> i & 1)


def check_carries():
    cnt=0
    for h in range(1,10):
        U=1<<h
        for D in range(U):
            sums=Counter()
            for Y in range(U):
                X=(Y+D)%U
                bits=tuple(((X>>i)&1)-((Y>>i)&1) for i in range(h))
                ss=0
                for i in range(h):
                    c=((Y%(2<<i))+(D%(2<<i)))>>(i+1)
                    ss+=c*((2<<i) if i<h-1 else -(h-1)*U)
                assert weight(X)-weight(Y)==weight(D)+ss
                sums[bits]+=1
                cnt+=1
            for bits,total in sums.items():
                assert total==1<<bits.count(0)
    print('Carry identities and signed multiplicities',cnt,flush=True)


def check_triangle():
    steps=atoms=0
    for T in [0,1,8,17]:
        for periodic in [False,True]:
            a=[1]+[int(periodic)]*(T+1)
            A=[]
            for m in range(T,129):
                A.append(a[0])
                b=advance(a,m+1)
                left=Counter()
                right=Counter()
                for k in range(-m-1,m+2):
                    left[k%(m+1)]+=b[abs(k)]*(m+1-abs(k))
                    right[(2*k)%(m+1)]+=2*a[abs(k)]*(m+1-abs(k))
                assert left==right
                steps+=1
                v=set()
                for j in range(1,m-T+1):
                    d=m+2-(1<<j)
                    if d<=0:
                        break
                    assert d not in v and a[d]>=A[-1-j]
                    v.add(d)
                    atoms+=1
                a=b
    print('Exact projected triangle steps',steps,'positive edge masses',atoms,flush=True)


def numerical(end):
    print('Exploration with T=0 exact values as target, doubles as arithmetic')
    print('n kappa remaining_total expected_total one_side_KS level_error relative_middle_gain extended_KS')
    a=np.zeros(end+2)
    tmp=np.empty_like(a)
    A=np.zeros(end+1)
    A[0]=a[0]=1.
    for n in range(1,end+1):
        tmp[:n+2:2]=a[:(n+3)//2]
        tmp[1:n+2:2]=0
        lo=n//2
        hi=n-lo
        tmp[n%2:n+1:2]+=0.5*(a[lo::-1]+a[hi:n+1])
        a,tmp=tmp,a
        A[n]=a[0]
        if n<128 or n&(n-1):
            continue
        J=int(sqrt(log2(n)))
        d=np.arange(1,n+1)
        e=n*a[0]+2*np.sum((n-d)*a[1:n+1])
        m=a[0]+2*np.sum(a[1:n+1])
        k=n*a[0]/e
        r=n/e*a[1:n+1]
        for j in range(1,J+1):
            r[n+1-(1<<j)]-=n/e*A[n-j]/(1<<j)
        assert np.min(r)>-1e-9
        err=np.max(np.abs(np.cumsum(r)-(1-k)*d/n))
        gain=(A[n]-A[n//2])/n
        total=2*r.sum()
        for j in range(J+1, n.bit_length()):
            r[n+1-(1<<j)]-=n/e*A[n-j]/(1<<j)
        assert np.min(r)>-1e-9
        err2=np.max(np.abs(np.cumsum(r)-(1-k)*d/n))
        print(n,*('%.8g'%v for v in (k,total,2*(1-k),err,n*m/e-2-k,
                          gain/(e/n**2),err2)),flush=True)


if __name__=='__main__':
    check_triangle()
    check_carries()
    numerical(1<<int(sys.argv[1] if len(sys.argv)>1 else 14))
