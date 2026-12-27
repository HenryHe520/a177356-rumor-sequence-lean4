"""Exact finite checks for the three-window reflection argument."""
from fractions import Fraction as F
from math import gcd
from random import Random


def row(k,offset,u):
    M = 1<<k
    z = {offset:u}
    w = {}
    for j in range(offset+1,3*k+2):
        p = 2*z[j-1]
        bit = int(p>M+j)
        z[j] = p-(M+j)*bit
        assert 1<=z[j]<=M+j+1
        w[j] = bit
    return z,w


def real():
    g = Random(942013)
    cells = 0
    rows = 0
    for k in (7,9,13,18,31,55,74,100,180,257):
        S = 1<<k
        d = min(k-1,3*k.bit_length())
        for u in (1,2,(S-d)//2,S-d,S-d+1,*[g.randint(1,S-d+1) for _ in range(24)]):
            z,w = row(k,-d,u)
            L = {}
            E = {i:w[i]^w[k+1-i] for i in range(1-d,d+1)}
            G = {i:w[2*k+i]^w[k+1-i] for i in E}
            for i in range(-d,d+1):
                for m in (0,1):
                    word = sum(w[i+m*k+1+j]<<(k-1-j) for j in range(k))
                    a = z[i+m*k]-word
                    assert abs(a)<=abs(i+m*k)+3
                    if m==0:
                        L[i] = a
                    else:
                        assert S*a == (z[i+2*k]+
                                sum((k+i+1+j)*w[k+i+1+j]*(1<<(k-1-j)) for j in range(k)))
            for i in range(-d,d):
                assert L[i+1] == 2*L[i]-(i+1)*w[i+1]-w[k+i+1]
                assert 2*L[-i-1] == L[-i]-i*(w[k+i+1]^E[-i])+(w[i+1]^E[i+1])
                assert w[2*k+i+1] == G[i+1]^E[i+1]^w[i+1]
                U = W = V = 0
                for j in range(d-i):
                    a = w[k+i+j+1]^E[-i-j]
                    U += a<<j
                    W += (j*a)<<j
                    V += (w[i+j+1]^E[i+j+1])<<j
                    assert (i*U+W-L[-i]-V)%(2<<j)==0
                    cells += 1
            rows += 1
    print("integer paths",rows,"reflected windows and lengths",cells)


def order(b):
    x,p = 2%b,1
    while x!=1:
        x,p = 2*x%b,p+1
    return p


def rho(a,b,p):
    B = 0
    x = a
    for j in range(1,p+1):
        bit,x = divmod(2*x,b)
        B = 2*B+j*bit
    assert x == a
    D = (1<<p)-1
    return F(b*B+p*a,b*D)


def lattice():
    pairs = loops = vals = 0
    for b in range(3,150,2):
        p = order(b)
        D = (1<<p)-1
        d = b//gcd(b,p)
        assert p<b and b>=d>=3
        for a in range(1,b):
            if gcd(a,b)!=1:
                continue
            alpha = F(a,b)
            r = rho(a,b,p)
            assert (D*r-p*alpha)%1==0 and D*r%1
            pairs += 1
            for s in (-b,17,b+3):
                x = (-(s)*alpha-r)%1
                assert (b*D)%x.denominator==0 and x!=0
                assert (2*x+(s+1)*(2*alpha%1)+rho(2*a%b,b,p))%1==0
                points = {int((x-i*p*alpha)%1*(b*D)) for i in range(d)}
                assert len(points)==d and 0 not in points
                hits = sum(2*t>b*D for t in points)
                assert min(hits,d-hits)>=(d-1)//2
                loops += 1
                vals += len(points)
    print("rational periods",pairs,"spacing cycles",loops,"distinct points per cycle summed",vals)
    for a,b,c in ((250,5,189),(500,5,105)):
        g = gcd(b*1000,a*c)
        assert pow(a,a*b*1000//g) < pow(a-1,(a-1)*b*1000//g)*(1<<(a*c//g))
    print("both binary entropy upper bounds checked by integer powers")


if __name__=="__main__":
    real()
    lattice()
