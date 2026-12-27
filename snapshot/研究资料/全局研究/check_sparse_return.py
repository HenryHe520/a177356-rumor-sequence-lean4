"""Small integer identities.  No test here certifies asymptotic savings."""
from fractions import Fraction as F
from itertools import product
from math import cos,pi,sin
from random import Random
rng=Random(137438953452)

def W(x):
    s=0
    while x:
        b=x&-x
        s+=(b.bit_length()-1)*b
        x-=b
    return s

def test_end():
    counts=[0]*5
    diffs=0
    for n in (12,16,21,24,32,48,64,83):
        P=1<<(3*n//8)
        p=P.bit_length()-1
        D=1<<(n-3); d=n-3
        N=1<<n
        L=1<<(n//10)
        for trial in range(150):
            a=rng.randrange(1<<(n//4))//L*L
            u=rng.randrange(L)
            B=N+P*rng.randrange(D//P)+a
            h=rng.randint(49*n//10,51*n//10)
            H=h-p-d
            y=rng.randrange(1,9)
            w=y.bit_length()-1
            f=2*n-(L.bit_length()-1)-w
            R=1<<(H-f)
            for v in range(8):
                T=B+v*D+u
                x=r=y
                word=0
                snapshots={0:y}
                for i in range(1,h+1):
                    b,r=divmod(2*r,T+i)
                    word=word*2+b
                    if i==H or i==f:
                        snapshots[i]=r
                assert (y<<h)==(T+h)*word-W(word)+r
                z,x0=divmod(word%(P*D),D)
                x=x0+z*D
                C0=(B+u+h)*x0-W(x0)+r
                assert C0%D==0
                C=C0//D
                assert ((T+h)*x-W(x)+r)==snapshots[H]*P*D
                assert W(x)==W(x0)+D*(W(z)+d*z)
                assert (C+v*x0+(a+u+H)*z+p*z-W(z))%P==0
                assert (C+v*x0+(T+H)*z+p*z-W(z))==P*snapshots[H]
                assert p*z-W(z)==sum(i*(1<<(p-i)) for i in range(1,p+1) if z>>(p-i)&1)
                counts[0]+=1
                counts[1]+=(z==0)
                counts[2]+=(z==P-1)
                counts[3]+=(x0!=0)
                A=word>>(h-f)
                E=f*A-W(A)
                Z=(y<<f)-(B+v*D)*A-E
                M=B+v*D+f
                X=F(Z-u*A,M)
                Y=(word>>(p+d))%R
                rho=F((H-f)*Y-W(Y),R)
                assert (M+u)*Y+R*rho+snapshots[H]==(Z-u*A)*R
                k=max(1,min(H-f,n*4//5))
                q=int((X%1)*(1<<k))
                trunc=F(k*q-W(q),1<<k)
                counts[4]+=(q==Y>>(H-f-k))
                front=R*X-F(R*u,M)*X-F(R,M)*trunc
                correction=F(R*u*u,M*(M+u))*X+F(R,M)*trunc-F(R,M+u)*rho
                assert front+correction==Y+F(snapshots[H],M+u)
                # Dropping the second term conceals the carry from the low word.
                diffs+=((C+(a+u+H)*z+p*z-W(z))%P!=0)
    print("checked, z=0, z=P-1, x0 nonzero, truncation aligned",counts)
    print("failure if v*x0 omitted",diffs)

def phi(m,t):
    if abs(t-round(t))<1.e-10:
        return 1.
    return (sin(m*pi*t)/(m*sin(pi*t)))**2

def test_kernels():
    n=0;peak=0.
    for U in (4,16,64,256):
        for t in [i/(2*U) for i in range(2*U)]+[rng.random() for _ in range(80)]:
            err=abs(sum(phi(U,t-(j+.5)/U) for j in range(U))-1)
            peak=max(peak,err)
            n+=1
            assert err<1.e-10
    print("kernel sums, max roundoff",n,"%.3g"%peak)

def test_weights():
    g=0;families=0
    for k in (1,2):
        alpha=F(k,2)
        for q in (0,-1,-2,-3,-4,-8,-20):
            x=F(2)**q; c=4*alpha*(1-x)
            beta=alpha*(1-2*x/(2+c))
            h=[F(0),F(1)]
            for j in range(2,75):
                h.append(h[-1]*j/(j+c))
            for j in range(1,72):
                G=F(j*(j-1),4)*(h[j-1]-h[j])+alpha*j*(F(j+1,j)**q*h[j+1]-h[j])
                assert G>=-beta*h[j]
                if j==1:
                    assert G==-beta*h[j]
                g+=1
            for j in range(1,7):
                masses=[rng.randint(1,11) for _ in range(j)]
                p=[F(a,sum(masses)) for a in masses]
                for flags in product(range(2),repeat=j):
                    S=[i for i in range(j) if flags[i]]
                    left=(1+sum((p[i] for i in S),F(0)))**q*h[j+len(S)]
                    right=h[j]-sum(h[j]-(1+p[i])**q*h[j+1] for i in S)
                    assert left>=right
                    families+=1
    print("generator inequalities, branching subsets (exact rationals)",g,families)

if __name__=="__main__":
    test_end()
    test_kernels()
    test_weights()
