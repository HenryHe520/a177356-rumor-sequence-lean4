"""Finite checks for signed words, block entropy and the two rational directions."""
from math import gcd, log2
from collections import Counter
import numpy as np


def log_interval(n):
    # n between 1 and 2^20.  Return integer lower/upper bounds for 2^21 log2(n).
    # y in [1,2) follows the mantissa by successive squarings, always rounded
    # down to a multiple of 2^-30. At each step y >= 1, so the log loss is
    # at most 2*2^-30; the weighted sum of losses is < 2^-29. Dropping the
    # final mantissa loses < 1 more unit in the returned scale.
    n=np.asarray(n,dtype=np.int64)
    b=np.searchsorted(1<<np.arange(21,dtype=np.int64),n,side="right")-1
    assert np.all(b>=0) and np.all(n<=1<<20)
    y=n<<(30-b)
    for _ in range(21):
        z=(y*y)>>30
        bit=(z>=1<<31).astype(np.int64)
        y=z>>bit
        b=b+b+bit
    return b,b+2


def entropy(g):
    A=1<<g
    f=np.ones(1,dtype=np.int64)
    for j in range(g):
        a=np.zeros(2*len(f)+1,dtype=np.int64)
        for p in range(3):
            a[p:p+len(f)*2:2]+=f
        f=a
    # By symmetry use D >= 0. Denominator C may be larger than 2^63.
    n=np.arange(A,0,-1,dtype=np.int64)
    f=f[A-1:]
    fl,fh=log_interval(f)
    nl,nh=log_interval(n)
    unit=1<<21
    C=g*A*A*unit
    # Split into small pieces so the individual exact int64 sums fit.
    def scaled_sum(x):
        return 2*sum(int(np.dot(n[k:k+8192],x[k:k+8192])) for k in range(0,A,8192))-A*int(x[0])
    lo=scaled_sum(fl+g*unit-nh)
    hi=scaled_sum(fh+g*unit-nl)
    if g==16:
        assert lo*10000>C*5613
    if g==20:
        assert lo*10000>C*5634
    print("g",g,"h_g bounds (outward, 1e-9)",lo*10**9//C,(hi*10**9+C-1)//C)


def exact_counts(limit=2048):
    f={0:1}
    for m in range(1,limit+1):
        a=Counter()
        for d,count in f.items():
            for y in (2*d,2*d-m,2*d+m):
                if abs(y)<=m+1:
                    a[y]+=count
        f=a
        if m<=12 or m&(m-1)==0:
            print("L",m,"C_L",f[0] if m<=64 else f"{f[0].bit_length()} bits",
                  "rate",round(log2(f[0])/m,7))


def word_values(b):
    v=np.zeros(1,dtype=np.int64)
    for i in range(b):
        v=np.r_[v,v+(i<<i)]
    return v


def check_directions():
    # For each possible D_0, count the largest mass of a condition fixing
    # W_b mod 2^b after the first v bits of the added-to binary word are known.
    # This counts the two possible integer differences for D_0 together.
    total=0
    worst=0
    for b,v in ((10,2),(12,3),(14,4)):
        M=1<<b
        w=word_values(b)
        y=np.arange(M,dtype=np.int64)
        for q in range(3,20,2):
            for P in range(1,q):
                if gcd(P,q)!=1:
                    continue
                ans=[]
                for u in (-(P*M)%q,-(P*M)%q-q):
                    D=(P*M+u)//q
                    digits=[(D>>i)&1 for i in range(v,b-1)]
                    i=k=0
                    while i+1<len(digits):
                        if digits[i]!=digits[i+1]:
                            k+=1
                            i+=2
                        else:
                            i+=1
                    if k<2:
                        break
                    ids=(((w[(y+D)%M]-w)%M)<<v)+(y%(1<<v))
                    z=int(np.bincount(ids).max())
                    assert z*4<=M>>v
                    ans.append((D,z/(M>>v)))
                if len(ans)==2:
                    assert ans[0][0]-ans[1][0]==1
                    worst=max(worst,ans[0][1]+ans[1][1])
                    total+=1
    assert total>0 and worst<=.5
    print("separate rational pairs",total,"largest sum of conditional maxima",worst)


if __name__=="__main__":
    for g in (1,2,4,8,16,20):
        entropy(g)
    check_directions()
    exact_counts()
