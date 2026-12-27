"""Finite checks for the triangular system. No asymptotic inference."""
from random import Random
from math import prod, ceil, log2
from fractions import Fraction
from itertools import product


def val(z):
    assert z
    return (z & -z).bit_length() - 1


def W(x):
    return sum(i << i for i in range(x.bit_length()) if (x >> i) & 1)


def diffs(rng):
    count = 0
    for _ in range(4000):
        i0 = rng.randrange(50)
        p, a = 8*rng.randint(-5,5)+5, 32*rng.randint(-5,5)
        steps = [rng.randint(1,22) for _ in range(rng.randint(1,6))]
        v = [prod(p+a*i for i in range(i0))]
        for j in range(sum(steps)):
            v.append(v[-1]*(p+a*(i0+j)))
        for h in steps:
            v = [b-a for a,b in zip(v,v[h:])]
        assert len(v) == 1 and val(v[0]) == 2*len(steps)+sum(map(val,steps))
        count += 1
    print("arbitrary-step valuations", count)


def recursions():
    count = 0
    for a, eta, d, L in product([Fraction(j,10) for j in range(1,10)],
                                  [Fraction(j,100) for j in (0,1,7,24,93)],
                                  (3,7,16,54,85,170),range(1,21)):
        if a*(d+L)>d:
            continue
        g = a*(d+L)
        for l in range(1,L+1):
            f = g
            for k in reversed(range(d+L-l)):
                f = min(g,max(k+l*eta,f-(1-a)))
            assert f<=a*g+(1-a)*l*eta
            g=f
        assert g <= (a**(L+1))*(d+L)+L*eta
        count += 1
    print("rank recursion", count)


def actual(rng):
    count, negative, lower, upper = 0,0,0,0
    for n in range(2,8):
        for rep in range(10):
            A = 32*rng.randint(1,2)
            P = 8*rng.randint(-5,4)+3
            c, d = rng.randint(-40,40), rng.randint(-7,6)
            k = (A << n)+d
            M = (1 << k)+(P << n)+c
            T = 7
            z = rng.randrange(1,M+1) if rep else 1
            states = [z]
            bits = []
            for r in range(1,T*k+n+1):
                b, z = divmod(2*z,M+r)
                if z==0:
                    b, z = b-1,M+r
                assert b in (0,1) and 1<=z<=M+r+1
                states.append(z)
                bits.append(b)
            def word(u,l):
                return int(''.join(map(str,bits[u:u+l])),2)
            for h in range(1,n+1):
                for j in range(T):
                    for i in range(j+1):
                        u=i*k+(j-i)*n
                        s=M+u+h
                        X=word(u,h)
                        Y=word(u+n,h)
                        Z=word(u+k,h)
                        assert (states[u]<<h)==s*X+states[u+h]-W(X)
                        E=states[u+h]-word(u+h,k)-(P+i*A)*word(u+h,n)
                        assert (W(X)-s*X-Z-(P+i*A)*Y-E)%(1<<h)==0
                        C=c+i*d+(j-i)*n+h
                        assert abs(E)<=abs(C)+3+abs(P+i*A)
                        assert 0<=((states[u]<<h)//(M+u))-X<=1
                        negative+=int(E<0)
                        lower=min(lower,E)
                        upper=max(upper,E)
                        count+=1
    print("path identities",count,"negative errors",negative,"range",lower,upper)


if __name__=="__main__":
    rng=Random(20261225)
    diffs(rng)
    recursions()
    actual(rng)
