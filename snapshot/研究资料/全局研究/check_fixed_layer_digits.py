"""Direct finite checks. They do not estimate the unspecified powers."""
import numpy as np
from itertools import product
from math import prod
from collections import defaultdict

def prefix_test():
    steps=0
    for n in range(5,11):
        N=1<<n
        for y in (1,2,3,N//3,N-1,N):
            length=2*n-2-(y.bit_length()-1)
            intervals={}
            actual=defaultdict(list)
            for T in range(N,2*N):
                lo=N
                hi=2*N-1
                z=y
                A=D=0
                for i in range(1,length+1):
                    b,u=divmod(2*z-1,T+i)
                    z=u+1
                    A=2*A+b
                    D=2*D+i*b
                    c=(y<<i)-D
                    assert z==c-T*A
                    lo=max(lo,(c-i+A)//(A+1))
                    if A:
                        hi=min(hi,(c-1)//A)
                    assert lo<=T<=hi
                    steps+=1
                assert A not in intervals or intervals[A]==(lo,hi)
                intervals[A]=(lo,hi)
                actual[A].append(T)
            assert all(s==list(range(intervals[A][0],intervals[A][1]+1)) for A,s in actual.items())
    print("Positive prefixes, interval and weighted identities:",steps,"steps")

def odd_history_test():
    cnt=0
    for n in range(6,12):
        N=1<<n
        H=n-3
        M=1<<H
        for y in (1,2,3,4,5):
            for x in range(1,M,2):
                W=sum((i<<i) for i in range(H) if x>>i&1)
                a=(W-y)*pow(x,-1,M)%M
                for T in range(N+a,2*N,M):
                    z=y
                    for i in range(H):
                        z,b=divmod(z+(T-i)*(x>>i&1),2)
                        assert not b and 0<z<=T-i-1
                    bits=0
                    for m in range(T-H+1,T+1):
                        b,z=divmod(z*2,m)
                        bits=2*bits+b
                    assert bits==x and z==y
                    cnt+=1
    print("Odd history, residue, backwards/forwards checks:",cnt,"triples")

def mask_test():
    count=0
    for m in range(1,9):
        x=np.arange(1<<m)
        for support in range(1<<m):
            s=0
            bound=1
            for i in range(m-1,-1,-1):
                if support>>i&1:
                    bound*=1+2*s
                    s=0
                else:
                    s+=1
            bound*=1+2*s
            # All assignments are included for small masks.
            for value in range(1<<m):
                if value&~support:
                    continue
                f=((x&support)==value).astype(float)
                l1=np.abs(np.fft.fft(f)).sum()/len(x)
                assert l1<=bound+1e-9
                count+=1
    print("All masks through eight bits, Fourier norm bound:", count)

def sample(n,y,q):
    w=y.bit_length()-1
    N=1<<n
    pos=[n+(n+3)//4-w,2*n-w-1,2*n-w,3*n+1-w,4*n-(n+3)//4-w]
    arr=np.zeros((q,32),dtype=np.int64)
    enters=visits=none=0
    for a in range(N,2*N,1<<16):
        T=np.arange(a,min(a+(1<<16),2*N),dtype=np.int64)
        z=np.full_like(T,y)
        code=np.zeros_like(T)
        H=np.zeros_like(T)
        r=T//n
        for i in range(1,4*n-w+1):
            b=(2*z>=T+i)
            z=2*z-b*(T+i)
            if i in pos:
                code=code*2+b
            if n-w<i<=4*n-w:
                H+=np.where(b,z<=r,T+i+2-z<=r)
                visits+=int(np.sum(np.minimum(z,T+i+2-z)<=r))
        none+=int(np.sum(H==0))
        enters+=int(H.sum())
        arr+=np.bincount(32*(T%q)+code,minlength=32*q).reshape(q,32)
    assert arr.sum()==N
    base=arr.sum(axis=0)
    tv=np.abs(base/N-1/32).sum()/2
    ctv=np.abs(arr-arr.sum(axis=1)[:,None]/32).sum()/(2*N)
    print(n,y,q,pos,N,"%.7f %.7f %.7f %.7f %.7f"%(tv,ctv,enters/N,visits/N,none/N),flush=True)

if __name__=="__main__":
    prefix_test()
    odd_history_test()
    mask_test()
    print("n y q positions #layers TV TV_given_class E_enter E_visits Pr(no new); ordinary")
    for n in [12,16,20]:
        for y,q in [(1,16),(2,17),(3,31)]:
            sample(n,y,q)
