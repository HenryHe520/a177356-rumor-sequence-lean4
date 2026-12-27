"""Exact rational checks for inserting the period of a rational slope."""
from fractions import Fraction as F
from math import gcd, lcm
from random import Random

def val(n):
    assert n > 0
    return (n & -n).bit_length()-1

def order(q):
    assert q % 2
    if q == 1:
        return 1
    y = 2 % q
    i = 1
    while y != 1:
        y = 2*y % q
        i += 1
    return i

def sw(B,h):
    return sum((h-j) << j for j in range(h) if (B >> j) & 1)

def rho(x):
    p,q = x.numerator,x.denominator
    v = val(q)
    head,a = divmod(p,q >> v)
    q >>= v
    P = order(q)
    block = ((1 << P)-1)*a//q
    return (sw(head,v) + v*F(a,q) + (sw(block,P)+P*F(a,q))/((1 << P)-1))/(1 << v)

def path(t,r,h):
    assert 1 <= r <= t
    B = 0
    for j in range(1,h+1):
        b,r = divmod(2*r,t+j)
        B = 2*B+b
        if r == 0:
            return j,B
    return 0,B

def family(x,d,s,J,c,h0):
    q = x.denominator
    v = val(q)
    q0 = q >> v
    P = order(q0)
    assert h0 > v
    B,rem = divmod((x.numerator << (h0-v))+c,q0)
    assert not rem and 0 < B < (1 << h0) and B%2
    assert B >> (h0-v) == int(x*(1 << v))
    A = q0*(J-rho(x))/c
    t = q0*((1 << h0)*J-sw(B,h0))/c
    E = t+h0-(1 << h0)*A
    D = lcm(A.denominator,E.denominator)
    a,e = int(A*D),int(E*D)
    Q = D*d
    odd = Q >> val(Q)
    g = gcd(odd,(1 << P)-1)
    rem = odd//g
    R = lcm(Q,lcm(P,order(rem))*gcd(g,rem))
    assert pow(2,R,odd) == 1%odd
    assert A > 0
    return A,E,D,a,e,R

def candidates():
    rng = Random(20261226)
    count = nline = ok = hit = big = even = 0
    for q in range(3,60):
        v = val(q)
        q0 = q >> v
        if q0 == 1:
            continue
        P = order(q0)
        for p in range(1,q):
            if gcd(p,q) > 1:
                continue
            x = F(p,q)
            for factor in (1,2,5,12):
                s = rng.randrange(q*factor)
                d = q*factor
                J = rng.randrange(-4,7)+int(x*s)-x*s
                delta = J-rho(x)
                assert delta != 0
                nline += 1
                for m in (1,3,5,7,9,11,13,15,17,19,21,23):
                    c = m if delta > 0 else -m
                    h0 = next((i for i in range(v+9,v+9+P)
                               if ((p << (i-v))+c)%q0 == 0), None)
                    if h0 is None:
                        continue
                    A,E,D,a,e,R = family(x,d,s,J,c,h0)
                    for j in (0,1,3,12,36):
                        h = h0+P*j
                        B = ((p << (h-v))+c)//q0
                        t = (1 << h)*A-h+E
                        assert t == q0*((1 << h)*J-sw(B,h))/c
                        pred = (a*(1 << h)+e-D*(h+s))%(D*d)==0
                        assert pred == ((t-s)%d==0)
                        assert pred == ((a*pow(2,h+R,D*d)+e-D*(h+R+s))%(D*d)==0)
                        if d == q and not v and m == 1:
                            assert pred
                        count += 1
                        if not pred:
                            continue
                        ok += 1
                        r = x*t+J
                        assert r.denominator == 1
                        if t > 4*q*(abs(J)+2) and 1 <= r < t:
                            assert path(int(t),int(r),h) == (h,B)
                            hit += 1
                            even += int(v>0)
                            big = max(big,int(t).bit_length())
    print("line/AP pairs",nline,"equations",count,"pass",ok,"direct",hit,"even q",even,"max bits",big)

def seeds():
    rng = Random(603017)
    count = even = long = 0
    for _ in range(16000):
        q = rng.randint(3,25)
        v = val(q)
        q0 = q >> v
        p = rng.randrange(1,q)
        if q0 == 1 or gcd(p,q) > 1:
            continue
        P = order(q0)
        d = q*rng.choice((1,2,3,5))
        x = F(p,q)
        t = rng.randint(2*q+1,160)
        r = min(t,max(1,int(x*t)+rng.randint(-3,4)))
        h,B = path(t,r,23)
        if h <= v or h < v+val(d) or B >> (h-v) != int((1 << v)*x):
            continue
        J = r-t*x
        C = (J-rho(x))/(F(B,1 << h)-x)
        assert C >= t-2*q and C.numerator%(1 << val(d))==0 and C.denominator%2
        odd = C.denominator*(d >> val(d))
        step = lcm(P,d)
        L = next((k for k in range(step,1801,step) if pow(2,k,odd)==1%odd),None)
        if L is None:
            continue
        L *= max(1,(h+2*P+10+L-1)//L)
        T = t-L+C*((1 << L)-1)
        assert T%d == t%d
        Y = x+(F(B,1 << h)-x)/(1 << L)
        tail = format(B,'0%db'%h)
        period = format(((p%q0)*((1 << P)-1))//q0,'0%db'%P)
        expected = int(tail[:v]+period*(L//P)+tail[v:],2)
        assert Y*(1 << (h+L)) == expected
        assert path(int(T),int(x*T+J),h+L) == (h+L,expected)
        count += 1
        even += int(v>0)
        long = max(long,h+L)
    print("insertions",count,"even q",even,"max word",long)

def examples():
    for p,q,s,r0 in ((1,3,0,0),(2,5,0,2),(3,7,0,0),(1,3,2,2)):
        x = F(p,q)
        J = r0-x*s
        c = -1 if J < rho(x) else 1
        P = order(q)
        h0 = next((h for h in range(8,8+P) if ((p << h)+c)%q==0),None)
        if h0 is None:
            print("no unit c for",x,J,c)
            continue
        A,E,*_ = family(x,q,s,J,c,h0)
        print("x",x,"J",J,"c",c,"h mod",P,"=",h0%P,"A",A,"E",E)
        for h in (h0,h0+P):
            t = int((1 << h)*A-h+E)
            r = int(x*t+J)
            assert path(t,r,h) == (h,((p << h)+c)//q)
            print("  t,r,h",t,r,h)

if __name__ == "__main__":
    examples()
    seeds()
    candidates()
