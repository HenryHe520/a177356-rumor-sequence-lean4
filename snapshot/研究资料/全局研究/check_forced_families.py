"""Borwein--Loring: exact forced blocks and the subsequent low-residue certificate."""
from math import log2, e
import sys

def valuation(z):
    assert z>0
    return (z & -z).bit_length()-1

def weight(x):
    if x<0: return 2-weight(-x-1)
    # Sum of the bit-index masks by repeated halving.
    w=0
    l=x.bit_length()
    m=1
    while m<l:
        k=((l+2*m-1)//(2*m))*(2*m)
        mask=(((1<<k)-1)//((1<<m)+1))<<m
        w+=m*(x&mask)
        m*=2
    return w

def slow_w(x):
    return sum(j<<j for j in range(x.bit_length()) if x>>j&1)

def parameters(u):
    B=1<<u
    P=1
    a=[2]
    exact=True
    while P*len(a)*u<=B:
        i=len(a)
        P*=i*u
        r=a[-1]
        new=(i*u-2)*r+2-weight(r-1)
        assert 0<new<=2*P
        if new+2*r>=B:
            exact=False
            P//=i*u
            break
        assert valuation(new)>=valuation(r)
        if u%2: assert valuation(new)>=i+1
        else: assert valuation(new)==1
        a.append(new)
    K=len(a)-1
    V=1<<valuation(a[-1])
    A=0
    p=K
    while p<2*K:
        B1=(p+1)*u*(A+p*u)+2
        if 2*B1+(p+1)*u>=V: break
        A=B1
        p+=1
    return K,p-K,a,P,exact

def check_actual(u):
    K,L,w,_,_=parameters(u)
    B=1<<u
    z=B-2
    X=0
    nstep=cases=0
    for p in range(K+L):
        bit=0
        before=z
        for j in range(1,u+1):
            m=B+p*u+j-2
            v=2*z
            # All admissible children, including eventually constant tails.
            legal=[(b,v-b*m) for b in (0,1) if 0<=v-b*m<=m+2]
            assert len(legal)==1,(u,p,j,legal)
            b,z=legal[0]
            assert 0<z<m+2
            bit=2*bit+b
            nstep+=1
        if p<K:
            assert bit==(w[p]-1 if p%2 else B-w[p])
            assert z==(B+(p+1)*u-w[p+1] if p%2 else w[p+1])
        else:
            if K%2==0:
                before=B+p*u-before
                bit=B-1-bit
                after=B+(p+1)*u-z
            else: after=z
            d=before-bit
            assert 1<=d<=p*u
            y=X-d
            X=weight(y)-((p+1)*u-2)*y
            assert (X-after)%(1<<valuation(w[-1]))==0
            assert (X<=(0) if (p-K)%2 else X>=(p+1)*u)
            cases+=1
    return nstep,cases

def exhaustive():
    tot=0
    for u in range(4,11):
        B=1<<u
        for p in range(1,10):
            c=(p+1)*u
            for A in range(B):
                F=(c-2)*A-weight(A)
                assert 0<=F<=p*u*B-c
                for v in [0,c//2,c]:
                    d=(F+v)//B
                    r=d*B-F
                    if not 0<=r<=B+c: continue
                    D=A+d
                    if 0<D<B+p*u:
                        assert 1<=d<=p*u
                        if d==1: assert r!=B+c
                        if d==p*u: assert r!=0
                        tot+=1
    return tot

def run(M=2300):
    assert all(weight(x)==slow_w(x) for x in range(1<<15))
    print("terminal comparisons",exhaustive())
    counts=[0,0]
    fail=[]
    print("u K extra valuation wK/(2P) span_gt terms_in_blocks omissions_in_blocks")
    for u in range(8,M+1):
        k,l,A,P,ex=parameters(u)
        if not ex:
            fail.append(u)
        if (u<=240 or u in [511,512,513,1001,2049]):
            n,r=check_actual(u)
            counts[0]+=n
            counts[1]+=r
        if u in [8,9,15,16,31,63,127,255,511,512,513,1001,2049,4095,M]:
            s=sum(((A[j]-1).bit_count() if j%2 else u-(A[j]-1).bit_count()) for j in range(k))
            print(u,k,l,valuation(A[-1]),f"{A[-1]/(2*P):.8f}", (k+l+1)*u-1,s,u*k-s)
    print("first stage tests",M-7,"conservative fallback K-1",fail[:30],"total fallback",len(fail))
    print("individual steps",counts[0],"extra blocks",counts[1], "exp(-1)",1/e)

if __name__=="__main__":
    run(int(sys.argv[1]) if len(sys.argv)>1 else 2300)
