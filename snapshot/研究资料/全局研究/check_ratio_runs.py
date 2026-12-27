"""Finite identities in the two-sided prefix-tree count, using integers."""
from fractions import Fraction as F
from random import Random
from check_ratio_lifts import ctail,weight
from math import prod

def lengths(g):
    # floor(-log2(2^j Tj)) with Tj = 3/(2g) 2^(1-j) + 11 2^-g
    return [max(0,((g<<(g-j))//((3<<(g-j))+11*g)).bit_length()-1)
            for j in range(1,g+1)]

def marks(v,D):
    g=len(D)
    return sum(((v>>(g-j-d))&((1<<d)-1))==((1<<d)-1)*(1-((v>>(g-j))&1))
            for j,d in enumerate(D,1))

def moment(D):
    # Leading bit and the g-1 XOR's between successive bits are independent.
    g=len(D)
    Q=[0]*(g+1)
    Q[g]=1
    for j in range(g-1,-1,-1):
        if D[j]==0:
            Q[j]=2*Q[j+1]
        else:
            Q[j]=2*Q[j+1]+Q[j+D[j]]
    return Q[0]<<D.count(0)

def test_moments(rng):
    tests=0
    for g in range(1,15):
        for _ in range(5):
            D=[rng.randrange(g-j) for j in range(g)]
            z=sum(1<<marks(i,D) for i in range(1<<g))
            assert z==moment(D)
            assert z*(1<<sum(D))<= (1<<g)*prod((1<<v)+1 for v in D)
            tests+=1
    print("exact moment comparisons",tests)
    for g in [64,65,100,120,128,256,384,1000,2026,4096]:
        D=lengths(g)
        assert all(0<=v<=g-j and (g<<(g-j))<=((6<<(g-j))+22*g)*(1<<v)
                   for j,v in enumerate(D,1))
        z=moment(D)
        assert z <= 1<<(g+16)
        print("g",g,"binary ceiling on extra cost",(z-1).bit_length()-g)

def test_pairs(rng):
    count=0
    for r in range(8,13):
        for a,u in [(F(1),2),(F(5,8),3),(F(1,4),4),(F(1,5),4)]:
            g=(1<<r)+u-2-r
            K=a*F(1<<u,1<<r)
            assert 3 <= g*K < 6*g/F(g-1) and K<F(1,10)
            for j in sorted({1,2,5,37,g//2,g-15,g-9,g-6,g-1,g}):
                h=1<<(j-1)
                x0,w0=[rng.randrange(h) for _ in range(2)]
                tail=F(1,3*(1<<(r+3)))
                x2=(x0+tail)/h
                x1=x2+F(1,(1<<u)*h)
                w2=(w0+F(1,2)+tail)/h
                w1=w2-F(1,(1<<r)*h)
                assert K*(x1-x2)==a*(w2-w1)
                # Non-dyadic common tails cancel. Compute c differences on the truncated pair.
                dx=ctail(x1-tail/h)-ctail(x2-tail/h)
                dw=ctail(w2-tail/h)-ctail(w1-tail/h)
                assert K*dx-a*dw==g*K*(x1-x2)
                assert w2-w1<=F(3,2*g*h)+F(11,1<<g)
                d=lengths(g)[j-1]
                for w,low in [(w1,1),(w2,0)]:
                    t=int(w*(1<<g))
                    assert ((t>>(g-j-d)) & ((1<<d)-1))==low*((1<<d)-1)
                    assert (t>>(g-j))%2==1-low
                count+=1
    print("equal projection pairs with actual splitting",count)

def test_codes(rng):
    for j in range(1,10001):
        assert weight(j)-weight(j-1)==2*(j&-j)-1
    for _ in range(3000):
        a,b=sorted(rng.randrange(1,1<<64) for j in range(2))
        x,y=F(a,1<<64),F(b,1<<64)
        m=rng.randrange(65)
        assert ctail(y)-ctail(x)<=m*(y-x)+F(1,1<<m)
    print("increment tests",10000,"one-sided slope tests",3000)

if __name__=="__main__":
    rng=Random(209)
    test_codes(rng)
    test_moments(rng)
    test_pairs(rng)
