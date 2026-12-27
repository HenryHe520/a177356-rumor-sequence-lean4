"""Integer certificate for the common binary digits and checks for the triple product estimate."""
from fractions import Fraction as Fr
from math import factorial,isqrt,lcm
from collections import Counter


def transfer_certificate():
    def arctan_inv(z,n):
        return sum(Fr((-1)**i,(2*i+1)*z**(2*i+1)) for i in range(n+1))
    # Machin's formula and alternating partial sums.
    pi_lo=Fr(314159,100000)
    assert pi_lo<16*arctan_inv(5,7)-4*arctan_inv(239,4)
    d=11
    m=1<<d
    L=10**9
    v=[]
    for i in range(m):
        x=pi_lo*min(i,m-1-i)/m
        u=sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(7))
        assert 0<u<=1
        a=u**3*L**2
        k=isqrt(a.numerator//a.denominator)
        if k*k<a:k+=1
        assert (k-1)**2<a<=k*k
        v.append(4*L+5*k)
    def adj(f):
        return [v[i//2]*f[i//2]+v[(i+m)//2]*f[(i+m)//2] for i in range(m)]
    f=[1]*m
    for _ in range(12):
        f=adj(f)
    g=adj(f)
    den=16*L
    assert all(10000*x<8409*den*y for x,y in zip(g,f))
    z=max(Fr(x,y*den) for x,y in zip(g,f))
    assert (8409**2*41)**500 * 2**393 < (10000**2*50)**500
    print("grid",m,"iterations",12,"max_ratio",float(z),"strictly_below",0.8409)
    print("checked (41/50)*(8409/10000)^2 < 2^(-393/500)")


def triple_counts():
    checks=0
    for A in [1,2,4,8,16,32]:
        for W in [A*A,2*A*A]:
            la=sum(1+3*A*W/lcm(i,j,k)
                   for i in range(A,2*A) for j in range(A,2*A) for k in range(A,2*A))
            for om in [0,1,9,13,22,30]:
                vals=Counter(h*(31*w+om)//31 for h in range(A,2*A) for w in range(W,2*W))
                assert sum(v**3 for v in vals.values())<=9*la
                for M in [max(1,A*W//4),A*W,2*A*W]:
                    f=Counter()
                    for n,v in vals.items():f[n%M]+=v
                    assert sum(q**3 for q in f.values())<=(2+4*A*W//M)**2*sum(v**3 for v in vals.values())
                    checks+=1
    print("product_and_folding_checks",checks)

if __name__=="__main__":
    transfer_certificate()
    triple_counts()
