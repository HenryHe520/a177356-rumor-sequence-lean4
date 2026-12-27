"""Original all-zero orbits versus the high-v2 lift with no common-center assumption."""
from collections import Counter, defaultdict
import numpy as np

def prefix(D):
    A=[0]
    for i in range(1,D+1):
        A=[2*x+i*b for x in A for b in (0,1)]
    G=defaultdict(list)
    for p,d in enumerate(A):G[d].append(p)
    return G

def classes(D,U):
    # v, B, r with integer inner states, last digit 1
    for v in range(1,D+2):
        leaves=[(v,0)]
        for i in range(D+1,D+U):
            leaves=[(2*z-i*b,2*w+b) for z,w in leaves for b in (0,1)
                    if 0<2*z-i*b<i+2]
        for z,w in leaves:
            r=2*z-D-U
            if 0<=r<=D+U+1:yield (v,2*w+1,r)

def expected(D,U,q,G,T):
    mask=(1<<(D+1))-1
    for v,B,r in T:
        j=(-q*B)&mask
        for p in G.get(j-v,()):
            A=(p<<U)+B
            assert (q*A+j)&mask==0
            yield (q*A+j)>>D,q*B+v,r,A

def direct(D,U,q):
    S=q<<U
    a=np.arange(2,S+1,2,dtype=np.int64)
    z=a.copy()
    A=np.zeros_like(z)
    small=np.zeros_like(z,dtype=np.bool_)
    for i in range(1,D+U+1):
        w=z*2
        b=w>=S+i
        z=w-b*(S+i)
        A=A*2+b
        if i==D:y=z.copy()
        if i<D+U:small|=(z==1)|(z==2)
    ok=(z<=D+U+1)&b
    return [(int(x),int(k),int(r),int(L)) for x,k,r,L
            in zip(a[ok],y[ok],z[ok],A[ok])],int((small&ok).sum())

def replay(D,U,q,row):
    S=q<<U
    x,k,r,L=row
    assert 2<=x<=S and not x%2
    z=x
    for i in range(1,D+U+1):
        b,z=divmod(z*2,S+i)
        assert b==(L>>(D+U-i))&1
        if i==D:assert z==k
        if i<D+U:assert z>2
    assert b==1 and z==r

def main():
    tot=lift=sources=small=zero=groups=hist=0
    for D in range(1,6):
        G=prefix(D)
        for U in range(D+(8*(D+2)-1).bit_length(),D+(8*(D+2)-1).bit_length()+3):
            T=list(classes(D,U))
            found=defaultdict(Counter)
            for q in range(1,(1<<(D+1))+1):
                tot+=1
                E=list(expected(D,U,q,G,T))
                if (q<<U)<=500000:
                    X,b=direct(D,U,q)
                    assert sorted(X)==sorted(E)
                    assert b==0
                    small+=b
                    sources+=q<<(U-1)
                else:
                    for row in E: replay(D,U,q,row)
                assert len(set(x for x,k,r,A in E))==len(E)
                lift+=len(E)
                zero+=sum(r==0 for x,k,r,A in E)
                by_state=Counter((k,r) for x,k,r,A in E)
                groups+=len(by_state)
                for (k,r),n in by_state.items():found[r][n]+=1
            freq=Counter(len(v) for v in G.values())
            for r,count in Counter(r for v,B,r in T).items():
                assert found[r]==Counter({k:n*count for k,n in freq.items()})
                hist+=1
    print('complete multiplier runs',tot,'enumerated actual starts',sources)
    print('lifted starts',lift,'first zeros',zero,'earlier 1 or 2 in enumerated set',small)
    print('D-step groups',groups,'target-specific histogram equalities',hist)
    big=0
    for D,U in [(7,25),(9,47),(10,382),(12,600),(14,1240)]:
        G=prefix(D)
        T=list(classes(D,U))
        even=0
        for q in [1,2,3,15,123,1357,(1<<(D+1))-1,(1<<(D+1))+3]:
            E=list(expected(D,U,q,G,T))
            for row in E:replay(D,U,q,row)
            big+=len(E)
            c=Counter((k,r) for x,k,r,A in E)
            even+=sum(n%2==0 for n in c.values())
            assert len({x for x,k,r,A in E})==len(E)
        print("D U suffixes even_groups_in_sample",D,U,len(T),even)
    print('additional big-integer replays',big)
if __name__=='__main__':main()
