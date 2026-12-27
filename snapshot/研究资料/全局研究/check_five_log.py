"""Exact finite checks of the forward / backward split and renewal bound."""
from fractions import Fraction as F
from math import factorial
from itertools import product
from random import Random


def W(x):
    y = 0
    while x:
        z = x & -x
        y += (z.bit_length()-1)*z
        x -= z
    return y


def forward():
    counted = 0
    zeros = 0
    signed = 0
    for n in range(4,10):
        for T in range(1<<n,2<<n):
            for y in [1,2,3,4,5]:
                z = y
                X = 0
                xs = [X]
                zs = [z]
                for i in range(1,5*n+1):
                    bit,z = divmod(2*z,T+i)
                    X = 2*X+bit
                    xs.append(X)
                    zs.append(z)
                for h in range(3*n+1,5*n+1):
                    H = min(h,4*n)
                    b = h-H
                    d = 2*n-2-(y.bit_length()-1)
                    L = 4
                    B=T//L*L
                    u=T-B
                    M=B+d
                    A=xs[d]
                    D=d*A-W(A)
                    V=xs[H]-(A<<(H-d))
                    R=1<<(H-d)
                    Z=(y<<d)-B*A-D
                    assert R*(Z-A*u)==(M+u)*V+(H-d)*V-W(V)+zs[H]
                    for flip in range(1+(b>0)):
                        x=(xs[h]%(1<<b))^flip
                        r=zs[h]+(T+h)*((xs[h]&1)-(x&1))*flip
                        assert (T+h)*x-W(x)+r == zs[H]<<b
                        assert (-((T+h)*x-W(x)))%(1<<b)==r%(1<<b)
                        # The same suffix index for another member of the group.
                        T2=T+(1<<b)*3
                        assert ((T2+h)*x-W(x)+r)%(1<<b)==0
                        assert abs((zs[H]<<b)-(M+u)*x) <= (h-d)*x+abs(r)
                        counted += 1
                        zeros += (r==0)
                        signed += (r<0)
    print("split identities, zeros, negative endpoints", counted,zeros,signed)


def all_histories():
    cnt = 0
    for T in range(9,23):
        for h in range(1,10):
            for word in range(1<<h):
                r=(3<<h)-(T+h)*word+W(word)
                for b in range(h+1):
                    x=word%(1<<b)
                    prefix=word>>b
                    H=h-b
                    assert ((T+h)*x-W(x)+r)==((3<<H)-(T+H)*prefix+W(prefix))<<b
                    cnt += 1
    print("unrestricted word splits",cnt)


def carry():
    # Rational angles. Test the same-cell condition and the retained digit formula.
    rand=Random(177356)
    ok=0
    for _ in range(50000):
        Q=1<<rand.randrange(1,9)
        P=1<<rand.randrange(3,9)
        m=rand.randrange(17,2000)
        a=rand.randrange(-30*m,30*m)
        z=rand.randrange(P)
        add=rand.randrange(-7,7)
        noise=rand.randrange(-m//40,m//40)
        # QX = a/m. Target displacement z/P + add + noise/(P*m).
        p0=(P*a)//m
        p1=(P*a+z*m+add*P*m+noise)//m
        if m//20+1 <= P*a%m <= m-m//20-1:
            assert (p1-p0-z)%P==0
        if abs(z*m+add*P*m+noise)*4<P*m and (4*a//m)%4==((4*(P*a+z*m+add*P*m+noise))//(P*m))%4:
            assert p0//P==p1//P
            ok+=1
        J=Q.bit_length()-1
        t=P.bit_length()-1
        d=p1%P
        value=sum((J+i)*(d>>(t-i)&1)*(1<<(t-i)) for i in range(1,t+1))
        assert value==(t+J)*d-W(d)
    print("retained digits 50000, matching early bins",ok)


def rate():
    # v*(1-p) is positive. Bound exp(-x) by the reciprocal series.
    for lam,upper in [(1,F(166210,10**6)),(3,F(187427,10**6))]:
        a=5
        c=F(1,10)
        p=F(1,1+a*lam)
        r0=p*lam
        v=c+1/p
        x=v*(1-p)
        s=sum(x**i/factorial(i) for i in range(65))
        rem=x**65/factorial(65)/(1-x/66)
        e_lo=1/(s+rem)
        e_hi=1/s
        qlo=c*(1-e_hi)/v
        qhi=c*(1-e_lo)/v
        wlo=(qlo-c*(1-p)*e_hi)/v
        whi=(qhi-c*(1-p)*e_lo)/v
        dlo=1/r0-a*qhi+wlo/r0
        dhi=1/r0-a*qlo+whi/r0
        assert dlo>0
        lo=r0-p*qhi/dlo
        hi=r0-p*qlo/dhi
        assert hi<upper and hi-lo<F(1,10**18)
        print("lambda",lam,"rate",float(hi),"strict upper",float(upper))


def cover():
    # Enumerate small lists and all mark assignments. Every full-length interval
    # covers at most one selected point, short intervals only cover their start.
    total=0
    a=5
    r0=F(1,6)
    for row in product([-1,F(1,12),F(1,2),F(2,3),F(4,3)],repeat=7):
        pts=[i for i,z in enumerate(row) if z>0]
        left=pts.copy()
        single=set()
        full=[]
        while left:
            i=left[0]
            z=row[i]
            if z<=a*r0 and (len(left)==1 or left[1]-i>=z/r0):
                single.add(i)
                left=left[1:]
            else:
                full.append(i)
                left=[j for j in left if j>=i+a]
        assert all(int(j in single)+sum(i<=j<i+a for i in full)==1 for j in pts)
        total+=1
    print("marked finite covers",total)


if __name__=="__main__":
    forward()
    all_histories()
    carry()
    rate()
    cover()
