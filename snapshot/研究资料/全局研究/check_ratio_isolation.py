"""Exact checks of the two window constraints, including the sign of kappa."""
from fractions import Fraction as Q
from math import gcd
from random import Random


def tails(L):
    x=L[:]
    y=[Q(0)]*len(x)
    for i in range(len(x)-2,-1,-1):
        x[i]=(x[i+1]+L[i])/2
        y[i]=x[i]+y[i+1]/2
    return x,y


def W(x):
    return sum(i << i for i in range(x.bit_length()) if (x>>i)&1)


def main():
    rng=Random(177356)
    total=small=negative=0
    for it in range(6000):
        q=rng.randrange(1,41)
        p=rng.randrange(1,q+1)
        if gcd(p,q)!=1: continue
        D=p+q
        k=Q(D*rng.randrange(128,256),512)
        if p<q and rng.randrange(2): k=-k
        g=rng.randrange(24,130)
        R=(p-k/(1<<g))/q
        assert 0<R<=1
        m=1
        while (1<<m)<abs(k)*g:m+=1
        M=1<<m
        assert 2*m<=g
        x,r=tails([Q(rng.randrange(2)) for _ in range(g+m+10)]+[Q(0)])
        y,s=tails([Q(rng.randrange(2)) for _ in range(g+m+10)]+[Q(0)])
        A=R*x[0]+y[0]
        B=R*r[0]+s[0]
        K=p*x[g]+q*y[g]
        J=p*r[g]+q*s[g]
        assert (K-q*(1<<g)*A-k*x[0]).denominator==1
        assert (J-q*(1<<g)*(B-g*A)-k*(r[0]-g*x[0])).denominator==1
        u0,v0=int(M*x[0]),int(M*y[0])
        U,V=int(M*x[g]),int(M*y[g])
        z=x[m]
        v,w=x[g+m],y[g+m]
        c=r[m]-z
        cv,cw=r[g+m]-v,s[g+m]-w
        assert max(c,cv,cw)<=1 and min(c,cv,cw)>=0
        c1=q*(1<<g)*M*A+k*u0
        c2=q*(1<<g)*M*(B-(g+m+1)*A)-k*(W(u0)+(g+1)*u0)+p*(W(U)+U)+q*(W(V)+V)
        assert (p*U+q*V-c1-k*z+p*v+q*w)%M==0
        assert (k*g*z-c2-k*c+p*cv+q*cw)%M==0
        total+=1
        negative+=k<0
        if M<=128:
            l=c1+min(0,k)-D
            h=c1+max(0,k)
            n=sum((p*i+q*j-l)%M<=h-l for i in range(M) for j in range(M))
            assert n*3<=5*D*M
            small+=1
    print("two congruences and two block reductions",total)
    print("negative kappa",negative,"complete grid counts",small)
    print("all exact checks passed")


if __name__=='__main__':main()
