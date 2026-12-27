"""Integer checks of long joint prefixes and the shortened square modulus code."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import log2
from check_joint_extremum import values


def line_points(n, p, q, j0, D, precision):
    assert Fraction(p, q).denominator == q
    N = 1 << n
    r0 = (-j0 * pow(p, -1, q)) % q
    start = N + (r0-N) % q
    data = {}
    depth = precision//2
    for m in range(start, min(2*N, start+5000*q), q):
        r = (p*m+j0)//q
        assert q*r-p*m == j0
        a, x, S = r, 0, 0
        for h in range(1, depth+1):
            b = int(2*a > m+h)
            S = 4*S + b*(4*a-m-h-2)
            x = 2*x+b
            a = 2*a-(m+h)*b
        assert S >> (precision-2*D) == (S+4*(m+depth+3)) >> (precision-2*D)
        data[m] = (x << depth, S, r)
    return data


def check(n, D, data, precision=192):
    unit = 1 << precision
    first = {}
    nrep = 0
    cases = defaultdict(set)
    for m,(x,S,r) in data.items():
        key = x >> (precision-D), (S%unit) >> (precision-2*D)
        i = first.setdefault(key,m)
        if m == i:
            continue
        y,s,t = data[i]
        u, v, w = m-i, r-t, (S//unit)-(s//unit)
        assert v*v == u*w
        p,q = Fraction(v,u).as_integer_ratio()
        assert not (u % (q*q))
        assert 0 <= p <= q
        # x is a truncation with at least precision/2 correct bits.
        assert max(abs(q*x-p*unit)-(q << (precision//2)), 0)**2*u <= (q << (precision-D))**2
        a = (q-1).bit_length()
        key0 = (a, x >> (precision-2*a), (S%unit) >> (precision-2*a))
        V = 2*p*q*r - p*p*m
        Jq = q*r-p*m
        assert V == p*p*m+2*p*Jq
        assert abs(Jq) <= 4*q
        assert q == 1 or ((V-2*p*Jq)*pow(p*p,-1,q*q)-m)%(q*q) == 0
        cases[key0].add((p,q,V%(q*q),Jq,m%(q*q)))
        nrep += 1
    return nrep, max(map(len, cases.values()),default=0)


def conditional_bits(n, data, k, phase, precision=192):
    v = Counter()
    for m,(x,s,_) in data.items():
        v[m%phase,x >> (precision-k), (s%(1<<precision)) >> (precision-2*k)] += 1
    return sum(a*log2(len(data)/(phase*a)) for a in v.values())/len(data)/k


if __name__ == '__main__':
    precision=192
    total = hits = 0
    for n in [8,10,12,14,16]:
        N = 1 << n
        D = n+2
        for r in [1,2, N//3, N-1]:
            data = values(N,r,D,precision)
            total += len(data)
            hits += check(n,D,data,precision)[0]
            if r == 1:
                print("one path n", n, "H/k at k=3, phase 4",
                      round(conditional_bits(n,data,3,4),6))
    print("single path positions and repeated words",total,hits)
    total = hits = worst = 0
    for n in [18,22,26,30]:
        D = n + n//6
        for p,q,j0 in [(38,199,131),(161,199,267),(117,157,229),(19,165,91)]:
            data = line_points(n,p,q,j0,D,precision)
            count,w = check(n,D,data,precision)
            total += len(data)
            hits += count
            worst = max(worst,w)
            print("independent starts",n,D,p,q,len(data),count,w)
    print("independent total, repeated, max candidates",total,hits,worst)
