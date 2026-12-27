"""Exact arithmetic checks for the three-window estimates. Python 3."""
from fractions import Fraction as F
from math import gcd
from random import Random
from collections import Counter
from functools import cache

rng = Random(211)
counts = Counter()
maximum = Counter()

def lg(x):
    if isinstance(x, int):
        return x.bit_length() - 1
    assert x >= 1
    n = x.numerator.bit_length() - x.denominator.bit_length()
    return n - (x < 1 << n)

@cache
def rho(p, q):
    if p == q:
        return F(2)
    seen, seq = {}, []
    while p not in seen:
        seen[p] = len(seq)
        seq.append(p)
        p = (p*2) % q
    h = seen[p]
    # Sum the fractional parts times 2^-i over the transient and cycle.
    def val(l):
        return F(sum(a << (len(l)-1-i) for i, a in enumerate(l)),
                 q << (len(l)-1)) if l else F(0)
    r = 1 << (len(seq)-h)
    return val(seq[:h]) + val(seq[h:])*r / ((r-1) << h)

def prev(t, z, l):
    if l == 0:
        yield 0
        return
    for b in (0, 1):
        x = z+t*b
        if x%2 == 0 and 2 <= x <= 2*t:
            for a in prev(t-1, x//2, l-1):
                yield 2*a+b

def low(t, z, p, q, I, m):
    # All feasible inverse words, far enough to test the first entrance.
    j = 0
    while True:
        entry = 1-(p&1)
        tested = False
        for X in prev(t, z, m):
            if not ((p+q*X)&1):
                continue
            W = sum((X>>k&1)*(k<<k) for k in range(m))
            assert (q*W-I)*pow(p+q*X, -1, q<<m)%(q<<m) == t%(q<<m)
            counts['inverse words'] += 1
            tested = True
        if tested:
            counts['delayed' if j else 'immediate'] += 1
            maximum['inverse delay'] = max(j, maximum['inverse delay'])
        if q%2 == 0:
            return
        b = 1-entry
        x = z+t*b
        if x&1 or not 2 <= x <= 2*t:
            return
        a = (p+q*b)//2
        J = q*(x//2)-a*(t-1)
        assert 2*(J-q*rho(a,q)) == I-q*rho(p,q)
        t,z,p,I = t-1,x//2,a,J
        j += 1
        assert j < 3*q + m*3 + 8

def proceed(t, z, choice):
    d = 2*z-t-1
    b = int(d >= 2 or (d == 1 and choice))
    y = 2*z-b*(t+1)
    assert 1 <= y <= t+2
    return b,y

def case(N, t, p, q, I, choice):
    z = (t*p+I)//q
    assert t*p+I == q*z
    if not 1 <= z <= t+1:
        return
    m = lg(N//q)//2
    M = 1<<m
    D = I-q*rho(p,q)
    assert abs(D) <= N//256
    low(t,z,p,q,I,m)
    counts['cases'] += 1
    dyad = q > 1 and not q&(q-1)
    if dyad:
        counts['dyadic' + (f' D={D}' if D in [0,1,2] else ' other')] += 1
    elif q==1:
        counts['endpoint'] += 1
    else:
        counts['odd' if q%2 else 'even nondyadic'] += 1
    # Normalize D.
    P,Q,L = p,q,False
    s = t
    if dyad:
        L = D<=0 or (D==1 and not choice)
        D -= 2*L
    elif abs(D)<F(1,8):
        counts['tiny'] += 1
        while Q%2 == 0 or abs(D)<F(1,8):
            b,z = proceed(s,z,choice)
            assert b == 2*P//Q
            s += 1
            P = 2*P%Q
            if Q%2 == 0:
                P,Q = P//2,Q//2
            else:
                D *= 2
            assert D == Q*z-P*s-Q*rho(P,Q)
    assert F(1,8) <= abs(D) <= N//128
    i = s-t
    maximum['forward delay'] = max(i, maximum['forward delay'])
    u,v = lg(F(N)/max(abs(D),F(1)))-5, lg(Q)
    a = P
    for k in range(u+v):
        b,z = proceed(s+k,z,choice)
        if k<u:
            r = int(2*a>Q or (2*a==Q and not L))
            a = 2*a-Q*r
            assert b==r
    w = s+u+v
    x = F(z,w)
    C = F((1<<(u+v)),Q)
    main = C*(P+D/(s+u))
    dist = lambda x: abs(x-round(x))
    assert dist(main-x) <= F(2<<v,s+u)+F(2,w)
    t0 = t % q
    B,A = divmod(t//q,M)
    H = q*M*B+t0+i+u
    coeff = C*D*M*M*q/(H*H)
    proj = C*(P+D/H)*M*M-coeff*A
    prefix = 0
    for k in range(2*m):
        b,z = proceed(w+k,z,choice)
        prefix = 2*prefix+b
    err = dist((prefix-proj)/(M*M))*(M*M)
    assert err <= 4
    maximum['error * 1e6, floored'] = max(int(err*10**6),
                         maximum['error * 1e6, floored'])

def main():
    for h in [16,21,32,49]:
        N = 1<<h
        for q in [1,2,4,8,16,32,64,128,256]+list(range(3,144)):
            for r in range(13 if q>1 and q&(q-1) else 44):
                p = rng.randrange(q+1)
                while gcd(p,q)>1:
                    p = rng.randrange(q+1)
                d = [0,1,2,0,1,2,0,-1,-2,4,-7,1,0,rng.randrange(-N//256+1,N//256)][r%14]
                I = round(q*rho(p,q))+d
                t0 = (-I*pow(p,-1,q))%q
                b = rng.randrange(N+q,2*N)
                t = (b-t0)//q*q+t0
                for choice in (0,1):
                    case(N,t,p,q,I,choice)
    for k,v in sorted(counts.items()):
        print(k,v)
    for k,v in sorted(maximum.items()):
        print('maximum',k,v)
    assert min(counts[k] for k in ['tiny','dyadic D=0','dyadic D=2','delayed']) > 0

if __name__=='__main__':
    main()
