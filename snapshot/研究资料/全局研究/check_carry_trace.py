"""Exact enumeration for the three-carry bound and comparison to the complex trace."""
from fractions import Fraction as F
from collections import Counter
from math import gcd, sqrt
import numpy as np

def W(x):
    return sum((j<<j) for j in range(x.bit_length()) if (x>>j)&1)

def carries(x,t,n):
    z=c=0
    for i in range(n):
        c=(c+((t>>i)&1)+((x>>i)&1))//2
        z|=c<<i
    assert 2*z==(W(x+t)-W(x)-W(t))%(2<<n)
    return z

def alignment(m):
    q=1<<m
    nums=[0,0]
    for t in range(q):
        tab=[carries(x,t,m) for x in range(q)]
        for x in range(q):
            cnt=Counter(((tab[u]-tab[x])*pow(u-x,-1,q))%q for u in range(1-x%2,q,2))
            nums[t%2]+=sum(a*a for a in cnt.values())
    # u and v each of opposite parity to x
    a,b=map(lambda z:F(8*z,q**4),nums)
    v=np.array([1.,0.])
    D=np.array([[.5,.25],[.25,.25]])
    for i in range(1,m): v=v@D
    assert float(b)<=sum(v)+1e-9
    upper=F(5,8)**(m-1)
    for d in range(1,m):
        r=m-1-d
        upper+=F(5,8)**(d-1+r-min(r,d))*F(3,4)**min(r,d)
    assert a<=upper
    print("carry",m,"even",a,"odd",b,"overall ratio",round(float((a+b)/2)**(1/m),7))

def test(g):
    q=1<<g
    tab=[W(i) for i in range(q)]
    L=np.arange(q,dtype=np.int64)
    W0=np.array(tab)
    M=W0[:,None]*L[None,:]+L[:,None]*W0[None,:]
    A=L[:,None]*L[None,:]
    total=0
    for beta in range(1,q,2):
        for D in range(q):
            U=np.exp(2j*np.pi*((beta*M+D*A)%q)/q)/q
            V=U@U.conj().T
            total+=np.trace(V@V@V).real
    total/=q*q/2
    exact=0
    used=0
    for a in range(q):
        for b in range(q):
            dx=(W0[(L+a)%q]-W0)
            db=(W0[(L+b)%q]-W0)
            for c in range(q):
                for d in range(q):
                    if (a*c-b*d)%q: continue
                    u=d*db-c*dx
                    v=b*(W0[(L+d)%q]-W0)-a*(W0[(L+c)%q]-W0)
                    freq=np.bincount((u[:,None]+v[None,:]).ravel()%q,minlength=q)
                    exact+=int(freq[0]-freq[q//2])
                    used+=q*q
                    if a%2 and d%2:
                        w=d*pow(a,-1,q)%q
                        assert c==b*w%q
                        phi=a*db-b*dx
                        phi2=d*(W0[(L+c)%q]-W0)-c*(W0[(L+d)%q]-W0)
                        assert np.all((u-w*phi)%q==0)
                        assert np.all((v*w+phi2)%q==0)
    val=F(exact,q**6)
    assert abs(float(val)-total)<1.e-10
    print("trace",g,"tuples after linear filter",used,"exact",val,"float",round(total,9))

if __name__=="__main__":
    for m in range(1,9): alignment(m)
    for g in range(1,5): test(g)
