"""Integer verification for the variable-length extension for extremum digits."""
from fractions import Fraction
from collections import Counter, defaultdict
from math import gcd
from check_joint_extremum import values
from random import Random


def rho(y):
    # Standard terminated expansion, except for 1.
    if y in (0,1):
        return 2*y
    p,q = y.numerator,y.denominator
    seen = {}
    k = u = 0
    while p not in seen:
        seen[p] = k,u
        u = 2*u+p
        k += 1
        p = 2*p%q
    s,v = seen[p]
    return Fraction(2*(u-v),q*((1 << k)-(1 << s)))


def actual():
    total = hits = 0
    sizes = []
    for n in (8,9,10,11,12,13,14,15,16):
        N = 1 << n
        D = (n+1)//2+1
        for x0 in (1,N//3,N):
            cnt = defaultdict(Counter)
            m0 = {}
            data = values(N,x0,D)
            for m,(x,S,r) in data.items():
                b = x >> (160-2*D)
                d = (S%(1<<160)) >> (160-2*D)
                cnt[b][d] += 1
                total += 1
                if (b,d) not in m0:
                    m0[b,d] = m
                    continue
                i = m0[b,d]
                _,S0,r0 = data[i]
                assert (r-r0)**2 == (m-i)*((S>>160)-(S0>>160))
                hits += 1
            sizes.append((n,x0,len(cnt),sum(max(z.values()) for z in cnt.values())))
    print('actual positions',total,'matches',hits)
    print('n, start, b-words, best guesses',sizes)


def point(m, r, prec, L):
    v = r
    prefix = cost = 0
    for i in range(1,prec+1):
        j = m+i
        b = int(2*v > j)
        cost = 4*cost + b*(4*v-j-2)
        prefix = 2*prefix+b
        v = 2*v-b*j
        assert 1<=v<=j
    a = cost >> (2*prec-2*L)
    assert a == (cost+4*(m+prec+2)) >> (2*prec-2*L)
    return prefix, a % (1 << (2*L))


def flogr(x):
    a,b = x.numerator,x.denominator
    k = a.bit_length()-b.bit_length()
    return k-int((a << max(0,-k)) < (b << max(0,k)))


def sample(n, y, I, cnt):
    p,q = y.numerator,y.denominator
    N, L = 1 << n, (n+1)//2+1
    assert q*q<N
    prec = 2*n+q+48
    den = 1 << prec
    plus = rho(y)
    minus = 2-rho(1-y)
    J = Fraction(I,q)
    a = (q-1).bit_length()
    sets = defaultdict(list)
    m0 = N+(-p*N-I)*pow(p,-1,q)%q
    for m in range(m0,m0+80*q*q,q*q):
        r = (p*m+I)//q
        if r <= 0 or r > m or m >= 2*N:
            continue
        assert (p*m+I)%q == 0
        x,digit = point(m,r,prec,L)
        sign = 1 if x*q >= p*den else -1
        assert not (x*q < p*den < (x+1)*q)
        D = abs(J-(plus if sign>0 else minus))
        assert D>0 and D >= Fraction(1,q*(1<<q))
        lower = min(abs(x*q-p*den),abs((x+1)*q-p*den))
        upper = max(abs(x*q-p*den),abs((x+1)*q-p*den))
        assert 5*m*lower >= 4*D*q*den and 5*m*upper <= 6*D*q*den
        j = max(0,flogr(Fraction(N*lower,q*den)))
        if 2*(a+j)>n:
            continue
        B = 1 << j
        b = x>>(prec-2*L)
        first = n+j if j else flogr(N/D)
        extra = n-2*a-2*j
        assert 0 <= first and first+extra < prec
        k = x >> (prec-first)
        k2 = x >> (prec-first-extra)
        sets[j,b,digit,sign].append((m,k,k2))
        cnt['samples'] += 1
        cnt['j positive'] += (j>0)
        cnt['q even'] += (q%2==0)
        cnt['dyadic'] += ((q&(q-1))==0)
        cnt['negative'] += (sign<0)
        cnt['small scale'] += (D < Fraction(1,100))
    for (j,b,digit,sign),data in sets.items():
        if len(data)==1:
            continue
        cnt['repeated groups'] += 1
        u = data[0][0]
        assert all((m-u)%(q*q)==0 for m,_,_ in data)
        assert max(k for m,k,r in data)-min(k for m,k,r in data) <= 16
        freq = Counter(t for m,k,t in data)
        cnt['equal extended pairs'] += sum(z*(z-1)//2 for z in freq.values())
        assert max(freq.values()) <= 32
        cnt['maximum after extending'] = max(cnt['maximum after extending'],max(freq.values()))


def lines():
    cnt = Counter()
    best = []
    for q in range(3,92,2):
        for p in range(1,q):
            if gcd(p,q)==1:
                y = Fraction(p,q)
                x = rho(y)*q
                best.append((abs(x-round(x)),y,round(x)))
    for delta,y,I in sorted(best)[:12]:
        sample(24,y,I,cnt)
        sample(26,y/2,I+y.numerator,cnt)
    rng = Random(20261226)
    for _ in range(135):
        q = rng.choice([2,3,4,5,7,8,11,14,15,16,27,36,63,81])
        y = Fraction(rng.randrange(1,q),q)
        q = y.denominator
        I = round(rho(y)*q)+rng.choice([-81,-10,-3,-1,1,3,10,18,99])*q
        sample(24,y,I,cnt)
    print('independent integer lines',dict(cnt))
    assert min(cnt[k] for k in ('j positive','q even','small scale','repeated groups')) > 0


if __name__=='__main__':
    actual()
    lines()
