"""Cross-check repeated prefixes by direct iteration and an independent
divisibility enumeration. The latter need only inspect possible differences."""
from math import gcd

def price(P,C):
    return sum((P-j)*(C&(1<<j)) for j in range(P))

def direct(N,P):
    sol=[]
    for u in range(N,2*N):
        for z in range(1,u+1):
            x=z
            first=0
            for m in range(u+1,u+1+P):
                b,x=divmod(2*x,m)
                first=2*first+b
                if x==0:break
            if not x:continue
            p=x-z
            for m in range(u+P+1,u+2*P+1):
                b,x=divmod(2*x,m)
                if not x or b!=((first>>(u+2*P-m))&1):break
            else:sol.append((u,z,p,first))
    return sorted(sol)

def enumerate_squares(N,P):
    B,M=1<<P,(1<<P)-1
    L=2*N+2*P
    sol=[]
    for p in range(P+1):
        lo=max(0,(B*p-L+P-1)//P)
        hi=min(M,(B*p+L)//P)
        for C in range(lo,hi+1):
            d=P*C-M*p
            D=price(P,C)
            g=gcd(C,M)
            if (D+p)%g:continue
            step=M//g
            start=((-D-p)//g*pow(C//g,-1,step)-N)%step+N
            for u in range(start,2*N,step):
                z=(u*C+D+p)//M
                t=z+p
                v=t+p-d
                if not (1<=z<=u and 1<=t<u+P and 1<=v<u+2*P):continue
                assert d and M*(P*z-u*p)==u*d+P*(D+p)
                # Intermediate positive representatives must also be normalized.
                a=v
                for j in range(2*P):
                    b=(C>>(j%P))&1
                    m=u+2*P-j
                    assert (a+m*b)%2==0
                    a=(a+m*b)//2
                    if j<2*P-1 and not (1<=a<m-1):break
                else:
                    assert a==z
                    sol.append((u,z,p,C))
    return sorted(sol)

if __name__=='__main__':
    total=sols=0
    for n in range(3,9):
        N=1<<n
        for P in range(n+2,2*n+5):
            assert 2**P>2*N+2*P
            a=direct(N,P)
            b=enumerate_squares(N,P)
            assert a==b,(N,P,set(a)^set(b))
            total+=sum(range(N,2*N))
            sols+=len(a)
        print("up to N",N,"positive starts tested",total,"squares",sols)
