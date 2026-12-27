"""Check the carry offsets, Fourier inequality, and the smaller-layer borrow reduction."""
from collections import defaultdict
from math import pi,cos
from functools import cache
import numpy as np

def W(x):return sum(j<<j for j in range(x.bit_length()) if x>>j&1)
def F(m,x):return m*x-W(x)

def carry():
    cases=0
    C={0}
    for a in range(2,16):
        if a%2==0 and all(x%2==0 for x in C):
            print('no odd carry',a,sorted(C),2*len(C))
        for g in range(1,4):
            V=defaultdict(int)
            for u in range(1<<(a+g)):V[W(u)%(1<<(a+g))]+=1
            for y in range(1<<g):
                if a<=9:
                    for p in range(4):
                        found=sum((F(p,X)+(y<<(a+p)))%(1<<(a+g+p))==0
                                  for X in range(1<<(p+a+g)))
                        assert found==V[y<<a]
                        cases+=1
        C={(x+a*b)//2 for x in C for b in (0,1) if not (x+a*b)%2}
    print('counts',cases,flush=True)

def fourier():
    c=cos(pi/8)
    assert c**10<.5
    cases=freq=0
    mx=0
    for h in range(2,15):
        M=1<<h
        k=np.arange(1,M,dtype=np.int64)
        val=np.log2(k&-k).astype(np.int64)
        for A,r in [(0,0),(3,-6),(M//3,1),(M-1,23)]:
            for d in range(h//2+1):
                for p in {0,(1<<d)-1}:
                    rows=np.zeros(M)
                    for x in range(p<<(h-d),(p+1)<<(h-d)):
                        if (x-A)%2:
                            rows[(W(x)-W(A)-r)*pow(x-A,-1,M)%M]+=1
                    assert rows.sum()==1<<(h-d-1)
                    rhs=c**np.maximum(0,h//2-d-val-2)/(1<<(d+1))
                    f=abs(np.fft.fft(rows)[1:])/M
                    assert np.all(f<=rhs+1e-12)
                    mx=max(mx,float(np.max(f/rhs)))
                    cases+=1
                    freq+=M-1
    print('fourier rows, coefficients, max ratio',cases,freq,mx,flush=True)

def verify_borrow(k,a,r,P):
    A=(1<<r)-1
    c=r-a
    ell=k+c
    assert c>=0 and P%2==0 and P>A
    m,rest=divmod(F(ell,P)-F(ell,A),1<<k)
    assert not rest
    b=((P>>r)&-(P>>r)).bit_length()-1+r
    U=A-P%(1<<r)
    C=(1<<k)-1-(P-(1<<r))
    assert C%(1<<b)==U and U%2
    assert F(ell,C)==(c+2-m)*(1<<k)-(1<<(b+1))
    y,q=divmod(F(ell,U),1<<b)
    s=ell-b
    assert not q and 1<=y<=s+1
    w=y
    first=0
    for j in range(1,b+1):
        t=s+j
        w=2*w-t*((U>>(b-j))&1)
        if j<b:
            assert 1<=w<=t+1
            if w>=t and first==0:first=(j,w-t)
    assert w==0
    flags=['upper','zero','one']
    if y>=s:return 'upper'
    assert F(s,C>>b)+y+2==(c+2-m)<<(k-b)
    v=y+2
    for i in range(s,c,-1):
        v,q=divmod(v+i*((C>>(ell-i))&1),2)
        assert not q and 1<=v<=i
    assert v==c+2-m
    if first and first[1]:
        assert 1<<(b-first[0])>=ell+2
        return 'one'
    return 'zero'

def actual():
    cases=points=0
    borrowed=defaultdict(int)
    examples=[]
    for k in range(7,17):
        S=1<<k
        for a in range(2,min(k-5,10)+1):
            T=S-a
            V=np.arange(T+1,dtype=np.int64)
            X=np.zeros_like(V)
            predicted={1+((S*x-W(x))>>a) for x in range(1<<a) if W(x)%(1<<a)==0}
            for j in range(1,2*k):
                m=T+j
                X=(X<<1)+(V*2>=m)
                V=V*2%m
                cur=set(map(int,np.flatnonzero(V==V[1])))
                if a<=j<=k:
                    assert cur==predicted
                    if a in (2,4,10):assert all(x%2 for x in cur)
                    cases+=1
                if j>k:
                    r=j-k
                    if V[1]!=m+2-(k-a+2)*(1<<r):break
                    for x in cur-predicted:
                        P=int(X[x])%S
                        if r<a and k+r-a+2<=1<<(r+1):continue
                        if F(k+r-a,(1<<r)-1)>=S:continue
                        z=verify_borrow(k,a,r,P)
                        borrowed[z]+=1
                        if len(examples)<3:examples.append((k,a,r,x,P,z))
                    predicted=cur
                points+=len(V)
    print('direct sets, visited points, new partners',cases,points,dict(borrowed),examples,flush=True)

def formal():
    cnt=defaultdict(int)
    for k in range(6,14):
        for a in range(2,min(8,k)):
            for r in range(a,min(k,10)):
                ell=k+r-a
                z=F(ell,(1<<r)-1)
                if z>=1<<k:continue
                for P in range(0,1<<k,2):
                    if (F(ell,P)-z)%(1<<k)==0:
                        cnt[verify_borrow(k,a,r,P)]+=1
    print('formal borrows',dict(cnt),flush=True)

if __name__=='__main__':
    carry()
    fourier()
    actual()
    formal()
