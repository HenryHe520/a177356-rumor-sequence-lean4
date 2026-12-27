"""Finite checks of the entropy recursion, row elimination and cyclic shifts."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
from check_sparse_layers import path,take,W

def rec(d,a,L):
    y=d*a
    for _ in range(L):
        v=y
        for k in range(d-1,-1,-1):
            v=min(y,max(k*a,v-1+a))
        x=max(min(k*a,y)-k*(1-a) for k in range(d+1))
        assert v==x
        if a>F(1,2):assert x<=(2-1/a)*y
        else:assert x==0
        y=x
        if y==0:return _,y
    return L,y

def checks():
    n=0
    for den in range(1,16):
        for num in range(den):
            for d in range(1,29):
                rec(d,F(num,den),13)
                n+=1
    print("recursion checked",n)
    a=F(7,10)
    for d in [1,2,3,4,8,16,32,64,128,256,512,1024]:
        j,y=rec(d,a,100)
        assert not y
        old=(d*7+2)//3
        print("alpha=7/10 D",d,"first zero L",j+1,"previous sufficient L",old,flush=True)

def det(A):
    if not A:return 1
    if len(A)==1:return A[0][0]
    return sum((-1)**j * a * det([r[:j]+r[j+1:] for r in A[1:]]) for j,a in enumerate(A[0]))

def valuation(v):
    if not v:return 10**6
    return (abs(v)&-abs(v)).bit_length()-1
def minor(A,k):
    return min(valuation(det([[A[i][j] for j in cols] for i in rows]))
       for rows in combinations(range(len(A)),k) for cols in combinations(range(len(A[0])),k))

def rowcheck(rng):
    count=0
    for _ in range(2000):
        d=rng.randrange(2,6)
        r=rng.randrange(2,d+1)
        a=[[rng.randrange(-28,29) for k in range(d)] for j in range(d+rng.randrange(2))]
        v=minor(a,r)
        if v>100:continue
        i=rng.randrange(len(a))
        e=rng.randrange(8)
        w=[rng.randrange(-100,100) for r0 in a]
        c=[[2**e*t-w[j]*u for t,u in zip(row,a[i])] for j,row in enumerate(a) if i!=j]
        assert minor(c,r-1)<=v+e*r
        count+=1
    print('row minor checks',count)

def cycle(rng):
    cnt=0
    for D in [2,3,4,5,7,9,10]:
        L=5
        for _ in range(20):
            g=rng.randrange(7,40)
            h=g//2
            n=D*g
            b=rng.randrange(1,D)*g
            top=rng.randrange(-3,4)
            da,db=rng.randrange(-3,4),rng.randrange(-3,4)
            A=13
            C=[-1,3]
            low=rng.randrange(-30,30)
            M=(A<<(n+top))+(C[0]<<(b+da))+(C[1]<<(n-b+db))+low
            if M<0:continue
            a=max(0,-top,-da,-db)
            Q=A<<(top+a)
            c=[C[0]<<(da+a),C[1]<<(db+a)]
            c0=low<<a
            assert M<<a==(Q<<n)+(c[0]<<b)+(c[1]<<(n-b))+c0
            v=rng.choice([1,M,M+1,rng.randrange(1,M+2)])
            T=(L+2)*n
            z,u=path(M,v,T,rng)
            shift=rng.randrange(g)
            for j in range(L):
                for i in range(D):
                    t=i*g+shift
                    y=t+j*n+h
                    x=take(u,y-h,h,T)
                    erh=(z[y]<<a)-Q*take(u,y,n,T)
                    req=((M+y)*x<<a)+Q*take(u,y+n-h,h,T)
                    for k,ex in enumerate([b,n-b]):
                        e,t2=divmod(t+ex,n)
                        if e:assert t2<t
                        erh-=c[k]*take(u,y,ex,T)
                        req+=c[k]*take(u,(j+e)*n+t2,h,T)
                    assert abs(erh)<=abs(c0)+((y+2)<<a)+Q+sum(map(abs,c))
                    assert ((W(x)<<a)-req-erh)%(1<<h)==0
                    cnt+=1
    print('cyclic identities with shifted exponents',cnt)
if __name__=='__main__':
    rng=Random(1773561224)
    checks()
    rowcheck(rng)
    cycle(rng)
