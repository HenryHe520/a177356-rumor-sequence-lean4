"""Exact clock and convolution identities, plus a small-size label comparison."""
from collections import Counter
from fractions import Fraction as Q
from math import exp
from random import Random


def wvals(h):
    out=[0]
    for j in range(h):
        out+= [x+(j<<j) for x in out]
    return out


def variance_check():
    count=0
    for d in range(1,12):
        L=2**d
        w=wvals(d)
        total=0
        for s in range(L):
            p=[0]*L
            for x,v in enumerate(w):
                p[(s*x-v)%L]+=1
            a=L//2
            # P_{s,d-1} = half the sum in the two lifts.
            assert all((p[j]+p[j+a])%2==0 for j in range(a))
            q=[(p[j]+p[j+a])//2 for j in range(a)]
            vv=sum((v-q[j%a])**2 for j,v in enumerate(p))
            assert vv==sum(t*t for t in p)-2*sum(t*t for t in q)
            total+=vv
            count+=1
        assert 2*total==L*L
    print("variance",count,"full periods",d,flush=True)


def conv(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]


def inv(a):
    out=[1/a[0]]
    for i in range(1,len(a)):
        out.append(-sum(a[i-j]*out[j] for j in range(i))/a[0])
    return out


def series():
    # Power series in marking variable z at z=0, all coefficients rational.
    # A single transition followed by Poisson observations has geometric jumps.
    rng=Random(300)
    L=12
    for _ in range(256):
        r=Q(rng.randint(1,64),128)
        v=Q(rng.randint(1,64),16)
        x=[-r,r]+[Q(0)]*(L-2)

        def back(x,v):
            b=[-v*t/2 for t in x]
            b[0]+=1
            return conv(x,inv(b))

        y=back(x,v)
        p=1/(1+r*v/2)
        assert y==[-r*p]+[r*p*p*(1-p)**(j-1) for j in range(1,L)]
        u=Q(rng.randint(1,512),16)
        assert back(y,u)==back(x,u+v)
        assert y==[X+v*Y/2 for X,Y in zip(x,conv(x,y))]
        assert sum(map(abs,y))<=2*r
    print("convolution and geometric marks",256,"coefficients",L,flush=True)


def odd(h):
    w=wvals(h)
    z=[0]*(1<<h)
    for x in range(1,len(z),2):
        z[(w[x]*pow(x,-1,len(z)))%len(z)]+=1
    return z


def labels():
    for H in [8,10,12,14,16,18]:
        m=3
        us=range((H+1)//2,H+1)
        mask=(1<<m)-1
        rows=[odd(j) for j in range(m,H+1)]
        for s in range(m,H):
            a,b=rows[s-m:s-m+2]
            assert all(2*x==b[i]+b[i+len(a)] for i,x in enumerate(a))
        laws=[Counter() for _ in rows[0]]
        for s in range(1<<H):
            word=sum((rows[i-m][(s+i)%2**i]>0)<<(H-i) for i in us)
            laws[s&mask][word]+=1
        overlap=0.
        for b,law in enumerate(laws):
            for word,n in law.items():
                prob=1.
                for i in us:
                    mass=rows[0][(b+i)&mask]
                    clear=exp(-4*mass/(i-m))
                    if word>>(H-i)&1:
                        assert mass>0
                        prob*=1-clear
                    else:
                        prob*=clear
                overlap+=min(prob/(1<<m),n/(1<<H))
        print("labels H",H,"m",m,"phases",1<<H,"TV",round(1-overlap,7),flush=True)


if __name__=="__main__":
    series()
    variance_check()
    labels()
