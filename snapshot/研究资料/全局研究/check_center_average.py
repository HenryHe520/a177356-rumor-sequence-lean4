"""Check the low-bit kernel exactly and compare center with neighbors."""
from math import sqrt
from collections import Counter
from itertools import product
import numpy as np
import sys
from check_difference_law import weight


def kernel(h,n):
    Q=1<<h
    p=Counter((n*x-weight(x))%Q for x in range(Q))
    return [sum(p[w]*p[(w+d)%Q] for w in range(Q)) for d in range(Q)]


def check():
    count=0
    for h in range(1,9):
        q=1<<h
        tab=[kernel(h,n) for n in range(q)]
        for t in range(q):
            assert sum(tab[(2*i-1)%q][(i+t)%q] for i in range(q))==q*q
            count+=1
        if h<=6:
            for n in range(q):
                mass=[0]*q
                for w in product([-1,0,1],repeat=h):
                    d=sum((n-j)*x*(1<<j) for j,x in enumerate(w))
                    mass[d%q]+=1<<w.count(0)
                assert mass==tab[n]
    print('Exact center-shift period sums',count, 'signed-digit distributions through h=6',flush=True)


def study(power):
    print('T=0 integer domain, empirical in double precision')
    print('N Q K mean_Y mean_without_center mean_model D_N max_partial_model_error kappa_N kappa_2N')
    M=1<<power
    a=np.zeros(M+2)
    b=np.zeros(M+2)
    a[0]=1.
    E=0.
    k=None
    for n in range(1,M+1):
        E+=a[0]+2*np.sum(a[1:n])
        b[:n+2:2]=a[:(n+3)//2]
        b[1:n+2:2]=0
        lo=n//2
        hi=n-lo
        b[n%2:n+1:2]+=0.5*(a[lo::-1]+a[hi:n+1])
        a,b=b,a
        if n<128: continue
        kap=n*a[0]/E
        if not n&(n-1):
            if k is not None:
                print(N,Q,K,*('%.9g'%x for x in (Y/N,Yav/N,model/N,D/N,err/N,k,kap)),flush=True)
            if n==M: break
            N=n
            k=kap
            Q=1<<(n.bit_length()//5)
            K=max(1,(1<<int((n.bit_length()-1)*0.60))//Q)
            D=err=Y=Yav=model=0.
        if n%2:
            v=(n+1)//2
            Y+=n*n*a[v]/E
            Yav+=n*n*(a[v-K*Q:v:Q].sum()+a[v+Q:v+(K+1)*Q:Q].sum())/(2*K*E)
        model+=0.5*(1-kap)
        D=max(D,abs(Y-Yav))
        err=max(err,abs(Yav-model))
    print('Conditional root',(sqrt(17)-3)/4)


if __name__=='__main__':
    check()
    study(int(sys.argv[1]) if len(sys.argv)>1 else 14)
