"""Integer checks of the odd parts, the phase direction and the triangle of real paths."""
from random import Random
from math import factorial
from fractions import Fraction

rng=Random(177356)

def nu(x):
    assert x
    return (x&-x).bit_length()-1

def make_U(b):
    P=1<<b
    table=[1]
    for i in range(1,P):
        table.append(table[-1]*(i if i&1 else 1)%P)
    assert table[-1]==1
    def U(n):
        a=1
        while n:
            a=a*table[n&(P-1)]%P
            n>>=1
        return a
    return U

def Hodd(i,b):
    P=1<<b
    S=i.bit_length()-1
    x=0
    for d in range(min(b,S+1)):
        for j in range(1,(i>>(S-d))+1,2):
            x+=pow(j,-1,P)<<d
    return x%P

def odd_parts(b):
    P=1<<b
    U=make_U(b)
    for i in range(1,130):
        f=factorial(i)
        H=sum((Fraction(1,j) for j in range(1,i+1)),Fraction())
        d=int(f*H)
        assert U(i)==(f>>nu(f))%P
        assert (d>>nu(d))%P==U(i)*Hodd(i,b)%P
    J=[]
    j=0
    for l in range(1,(1<<(b-2))+1):
        j+=1<<(2*b*l)
        if l%2==0: J.append(j)
    S=j.bit_length()+b
    g=2*rng.randrange(1,100)+1
    X=set()
    Y=set()
    for j in J:
        x=pow(g,j,P)*U(j)%P
        i=(1<<S)+j
        y=pow(g,i-1,P)*U(i)*Hodd(i,b)%P
        X.add(x);Y.add(y)
    assert X==set(range(1,P,8))
    assert len(Y)==P//8 and len({y%8 for y in Y})==1
    print("b",b,"coset sizes",len(X),len(Y),"max index bits",S+1)

def phase(b,N):
    P=1<<b
    checks=0
    for _ in range(N):
        q=rng.randrange(1,P,2)
        iq=pow(q,-1,P)
        g=rng.randrange(1,50)
        d=rng.randrange(3,15)
        R=rng.randrange(1,5)
        a=rng.randrange(R)
        t=rng.randrange(P)
        u=[1];v=[0]
        for i in range(d):
            u.append(g*(i+1)*u[-1]%P)
            v.append((g*(i+1)*v[-1]+u[-2])%P)
        # Sample a y_j-x_j in the kernel with first differing block a.
        lam=rng.randrange(1,P)
        def matrix(n):
            return [[rng.randrange(P) for i in range(n)] for j in range(R)]
        def solve(rhs,lower,heads,n):
            V=[]
            for k in range(R):
                Z=[heads[k]]
                for i in range(n):
                    Z.append((g*(i+1)*Z[-1]+iq*(rhs[k][i]-sum(
                        lower[k][i]*(v0[i]+v0[i+1]) for v0 in V)))%P)
                V.append(Z)
            return V
        ker=solve([[0]*(d-1) for j in range(R)],matrix(d-1),
                  [0]*a+[lam]+[rng.randrange(P) for j in range(R-a-1)],d-1)
        assert ker[a]==[lam*u[i]%P for i in range(d)]
        B=matrix(d)
        L=matrix(d)
        heads=[rng.randrange(P) for k in range(R)]
        diff=solve([[(B[j][i]-t*ker[j][i])%P for i in range(d)] for j in range(R)],L,heads,d)
        base=solve(B,L,heads,d)
        assert diff[:a]==base[:a]
        for i in range(d+1):
            assert (diff[a][i]-base[a][i]+iq*lam*t*v[i])%P==0
            checks+=1
    print("phase bits",b,"systems",N,"coordinate checks",checks)

def W(X,h):
    return sum(j*(1<<j) for j in range(h) if X>>j&1)

def real(R,n,A,c,q,h,T):
    k=sum(a<<(i*n) for i,a in enumerate(A))
    M=(q<<k)+c
    assert h<=n and k>=R*n
    pos={(j,u,i):i*k+(R*(j-i)+u)*n for j in range(T+1)
        for i in range(j+1) for u in range(R)}
    last=max(pos.values())+h
    z=rng.randrange(1,M+1)
    word=0
    want={s+h for s in pos.values()}
    rs={}
    for s in range(1,last+1):
        m=M+s
        b=2*z>=m+1
        z=2*z-m*b
        assert 1<=z<=m
        word=word*2+b
        if s in want: rs[s]=z
    def bits(s,l):
        return (word>>(last-s-l))&((1<<l)-1)
    X={key:bits(s,h) for key,s in pos.items()}
    count=left=wrap=neg=0
    for (j,u,i),s in pos.items():
        if j==T: continue
        y=s+h
        l=M+y
        x=X[j,u,i]
        assert bits(y,k)%(1<<h)==X[j+1,u,i+1]
        E=rs[y]-q*bits(y,k)
        rhs=l*x+q*X[j+1,u,i+1]
        for r in range(1,R+1):
            j1=j+(u+r>=R)
            Z=X[j1,(u+r)%R,i]
            assert Z==bits(y,r*n)%(1<<h)
            E-=i*A[r]*bits(y,r*n)
            rhs+=i*A[r]*Z
            wrap+=r<R and i>0 and j1>j
        assert abs(E)<=abs(c+i*A[0]+(R*(j-i)+u)*n+h)+2+q+i*sum(map(abs,A[1:]))
        assert (W(x,h)-rhs-E)%(1<<h)==0
        neg+=E<0
        left+=i==0
        count+=1
    print("R n k h",R,n,k,h,"equations",count,"left",left,"wrap",wrap,"negative E",neg)

if __name__=="__main__":
    for b in range(3,9): odd_parts(b)
    for b in [7,13,24,48]: phase(b,500)
    for n in (5,7,10,12): real(1,n,[0,1],0,1,n,9)
    real(1,9,[-3,4],-237,7,7,10)
    real(2,5,[1,-3,1],181,5,5,8)
    real(2,6,[4,2,1],-99,1,4,5)
    real(3,4,[0,1,-1,1],-84,3,4,5)
    real(4,3,[3,-4,7,-2,1],26,1,3,6)
