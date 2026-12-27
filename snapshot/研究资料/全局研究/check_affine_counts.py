"""Integer checks for counts with a reference and two different ending layers."""
from math import log2
from random import Random
import numpy as np

def W(x):
    return sum(l<<l for l in range(x.bit_length()) if x>>l&1)


def table(s,h,A=0,r=0):
    # Low-bit lift, with no restrictions on intermediate representatives.
    prev=[0]
    for l in range(h):
        prev=[x for y in prev for x in (y,y+(1<<l))
              if (x-A)&1 and (s*(x-A)-W(x)+W(A)+r)%(2<<l)==0]
    return prev


def valid(s,h,x,z):
    # Reverse the whole history, including a check on the starting boundary.
    for i in range(h):
        if z<0 or z>=s-i or (not z and i>0): return False
        z+= (s-i)*(x>>i&1)
        if z&1: return False
        z//=2
    return 1<=z<=s-h


def actual():
    cnt=bad=0
    for T in range(12,132):
        for g in (0,1,3):
            ref=[(y,y) for y in sorted(set([1,2,3,T//4,T//2,T-1,T]))]
            B=[0]*(T-g+1)
            z=list(range(T-g+1))
            for i in range(T-g+1,T+1):
                B=[2*c+(2*a)//i for c,a in zip(B,z)]
                z=[(2*a)%i for a in z]
            seen={y:{t for t in range(1,T-g+1) if z[t]==y} for y,_ in ref}
            for j in range(1,14):
                s=T+j
                b,z=map(list,zip(*(divmod(2*x,s) for x in z)))
                B=[2*c+d for c,d in zip(B,b)]
                if not g:
                    for r in (0,1):
                        f=table(s,j,0,r)
                        legal={x for x in f if valid(s,j,x,r)}
                        assert legal=={B[i] for i in range(1,T+1) if z[i]==r and b[i]}
                        bad+=len(f)-len(legal)
                        cnt+=1
                for k,(y,A) in enumerate(ref):
                    # A during first call is current target value, from T onward.
                    bit,A=divmod(2*A,s)
                    ref[k]=y,A
                    prev=seen[y]
                    now={i for i in range(1,T-g+1) if z[i]==A}
                    assert prev<=now
                    if A:
                        # Recover the actual target word independently.
                        x=y
                        a=0
                        for ii in range(T+1,s+1):
                            d,x=divmod(2*x,ii)
                            a=2*a+d
                        assert x==A
                        f=table(s,j+g,a,(1<<j)*y)
                        legal={w for w in f if valid(s,j+g,w,A)}
                        assert legal=={B[i] for i in now-prev}, (T,g,y,j,a,A,legal,now-prev,B)
                        bad+=len(f)-len(legal)
                        cnt+=1
                    seen[y]=now
    print("real paths vs. filtered lifts",cnt,"invalid formal words removed",bad,flush=True)


def spectrum():
    rng=Random(58)
    count=0
    for b in range(1,9):
        q=1<<b
        X=np.arange(q)
        w=np.array([W(i) for i in range(q)])
        for _ in range(90):
            S,d,A,B,v0,v1=[rng.randrange(-100,100) for i in range(6)]
            a1,a2=2*A+1,2*B+1
            P=[np.bincount(((S+dd)*X-w)%q,minlength=q)
               for dd in (0,d)]
            T=[np.fft.fft(row)/q for row in P]
            # forward FFT, product in t, substitution v_i - a_i*t
            C=np.fft.fft(P[0][(v0-a1*X)%q]*P[1][(v1-a2*X)%q])/q
            for h in [rng.randrange(q),1,0]:
                Y=((-h-a1*X)*pow(a2,-1,q))%q
                E=np.sum(T[0]*T[1][Y]*np.exp(2j*np.pi*((v0*X+v1*Y)%q)/q))
                assert abs(C[h]-E)<1e-8
                assert abs(C[h])<=np.sum(abs(T[0]*T[1][Y]))+1e-8
                count+=1
    print("affine spectral identities",count,flush=True)


def periods():
    count=0
    for h in range(1,11):
        Q=1<<h
        for j in range(1,h+1):
            for d in (0,1,2,10):
                z=sum(len(table(s,h,9,2))*len(table(s+d,j,10,4)) for s in range(Q))
                x=sum(len(table(s,j,9,2))*len(table(s+d,j,10,4)) for s in range(1<<j))
                assert z==x*(1<<(h-j))
                count+=1
    print("unequal depths and layer shifts",count,flush=True)


if __name__=="__main__":
    spectrum()
    actual()
    periods()
