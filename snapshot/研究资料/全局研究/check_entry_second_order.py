"""A second order check by forbidden runs for the uniform comparison.
Exact small cases, then a rapidly evaluated recurrence without stepping 2^m times."""
from decimal import Decimal as D, localcontext
from itertools import product

def avoid(m,k):
    p=D(2)**(-m)
    # homogeneous relation t^m = t^(m-1)-p
    def mul(a,b):
        z=[D(0)]*(2*m-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j]+=x*y
        for i in range(2*m-2,m-1,-1):
            z[i-1]+=z[i]
            z[i-m]-=p*z[i]
        return z[:m]
    a=[D(1)]+[D(0)]*(m-1)
    x=[D(0),D(1)]+[D(0)]*(m-2)
    # sequence starts at k=1. k=m gives 1-2p.
    k-=1
    while k:
        if k&1:
            a=mul(a,x)
        x=mul(x,x)
        k>>=1
    return sum(a)-2*p*a[-1]

def direct(m,h):
    count=0
    for bits in product([0,1],repeat=m+h):
        ok=0<sum(bits[:m])<m
        for i in range(h):
            if sum(bits[i+1:i+1+m])==m*(1-bits[i]):
                ok=False
        norep=all(0<sum(bits[i:i+m])<m for i in range(h+1))
        assert norep==ok
        count+=ok
    return D(count)/(1<<(m+h))

if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec=130
        for m in range(2,9):
            for h in range(9):
                assert avoid(m,m+h)==direct(m,h)
        print("63 exhaustive run and entrance counts OK")
        print("uniform, initial exclusion included, p=2^-m, h=2/p")
        print("m Pr(no hit) (-ln P - hp)/(h p^2 log2(1/p))")
        for m in [4,5,6,8,10,12,16,20,32,48,64,80,100]:
            q=avoid(m,m+(2<<m))
            p=D(2)**(-m)
            print(m,format(q,".20f"),format((-q.ln()-2)/(2*p*m),".12f"),flush=True)
