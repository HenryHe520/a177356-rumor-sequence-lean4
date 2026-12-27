"""Finite checks of the shift rule for rational directions and the entropy code."""
from collections import Counter
from itertools import product
from math import gcd, log2
from random import Random
from fractions import Fraction as F


def v2(q):
    return (q & -q).bit_length()-1


def nearby():
    rng = Random(269)
    tests = reductions = flips = 0
    for _ in range(1500):
        n = rng.randrange(72,320)
        h = rng.randrange(16,78)
        a = rng.randrange(1,n//3)
        q0 = rng.randrange(3,1 << (n//2),2)
        q = q0 << a
        p = rng.randrange(1,q)
        if gcd(p,q) != 1:
            continue
        x = F(p,q)+F(rng.choice((-1,1)),q << (3*n+h))
        addr = {}
        for k in range(n//3+6):
            y = x*(1 << k) % 1
            z = y.limit_denominator((1 << n)-1)
            assert abs(z.denominator*y-z.numerator) <= F(4,1 << (n+h))
            addr[k] = z
        for _ in range(70):
            s,t = sorted(rng.sample(list(addr),2))
            p1,p2 = addr[s],addr[t]
            u,v = p1.denominator.bit_length()-1,p2.denominator.bit_length()-1
            if t-s > n-v+h-6:
                continue
            gap = t-s
            assert (p1*(1 << gap)) % 1 == p2
            assert v == u-min(gap,v2(p1.denominator))
            tests += 1
            reductions += int(v<u)
            flips += int(s<a<t)
        es = Counter(k+2*(p.denominator.bit_length()-1) for k,p in addr.items())
        assert max(es.values()) <= 2
    print("rational direction pairs",tests,"decrease",reductions,"across turn",flips)


def entropy(Y,k):
    C = Counter(Y[i:i+k] for i in range(len(Y)-k+1))
    n = sum(C.values())
    return log2(n)-sum(x*log2(x) for x in C.values())/n


def code_check():
    checks = probs = 0
    rng = Random(177356)
    for m in range(4,13):
        K = min(m//2,4)
        ys = list(product(range(2),repeat=m))
        P = dict.fromkeys(ys,2**(-m-1))
        for k in range(1,K+1):
            w = {y:2**(-(m-k+1)*entropy(y,k)/k) for y in ys}
            W = sum(w.values())
            assert W <= k*4**k*(m+1)**(2**k)
            for y in ys:
                P[y] += w[y]/(2*K*W)
            probs += len(ys)
        assert abs(sum(P.values())-1) < 1e-10
        B = log2(2*K*K*4**K*(m+1)**(2**K))/m
        for _ in range(100):
            j = rng.randint(m,100)
            y = tuple(rng.randrange(2) for _ in range(j+m))
            costs = [-log2(P[y[i:i+m]])/m for i in range(j)]
            assert max(costs) <= 1+1/m
            for k in range(1,K+1):
                mass = sum(entropy(y[i:i+m],k) for i in range(j-m+1))
                assert mass <= (j-k+1)*entropy(y[:j],k)+1e-8
                assert sum(costs)/j <= entropy(y[:j],k)/k + B + m/j + 1e-8
                checks += 1
    print("words and lengths",probs,"profile inequalities",checks)

def holes():
    rng = Random(1110)
    counts = windows = 0
    for V in (64,128,256):
        for trial in range(180):
            # Integer units of 1/16 bit.
            f = [0]
            for k in range(64):
                c = rng.choice((0,1,8,15,16)) if trial%3 else (0 if k%2==0 else 16)
                for i in range(V//8):
                    f.append(f[-1]+c-8)
            E = set()
            for s in range(2*V):
                v = rng.randrange(V,2*V+1) if trial%3 else V
                e = s+2*v
                if max(f[s:s+3*v+1]) <= f[s]+12 and f[e] >= f[s]-12:
                    E.add(e)
            counts += len(E)
            for e in E:
                for m in (V//4,V//2):
                    d = m//2
                    for l in range(e-m,e-d+1):
                        r = l+d
                        if f[r]-f[l] < -6*d and 4*d>24:
                            assert not E.intersection(range(r-d//4,r+1))
                            windows += 1
    print("local maxima",counts,"empty intervals",windows)
    assert windows


def real_paths():
    rng = Random(5984630)
    ns = qs = pairs = 0
    for n in range(9,17):
        N = 1 << n
        for _ in range(3):
            z = rng.randrange(1,N)
            # Positive representatives, including the layer itself on a multiple.
            Z = [z]
            b = []
            for i in range(N+1,2*N+5*n):
                u,w = divmod(2*z-1,i)
                assert u in (0,1)
                z = w+1
                Z.append(z)
                b.append(u)
            # For a small finite test use h=0, and keep only pairs with
            # the certified bound (2) from enclosing extra bits.
            length = 2*n
            k = 4*n
            old = {}
            by = [None]*N
            x = 0
            for j in range(len(b)-1,-1,-1):
                x = (x >> 1)+(b[j] << (k-1))
                if j>=N:
                    continue
                key = x >> (k-length)
                if key in old:
                    u = old[key]
                    z = F(Z[u]-Z[j],u-j)
                    p,q = z.numerator,z.denominator
                    if 0<p<q and q>>v2(q)>1:
                        err = q*x-(p << k)
                        if max(abs(err),abs(err+q)) <= 4 << (k-n):
                            by[j] = z
                            qs += 1
                old[key] = j
            ns += N
            for u,z in enumerate(by):
                if z is None:
                    continue
                for j in range(u+1,min(u+n,N)):
                    if by[j] is None:
                        continue
                    v = by[j].denominator.bit_length()-1
                    if j-u <= n-v-6:
                        assert by[j] == (z*(1 << (j-u)))%1
                        pairs += 1
    print("positive representative windows",ns,"test fractions",qs,"nearby pairs",pairs)


def targeted_pairs():
    from check_ray_lifts import rho
    n,h = 34,5
    N = 1 << n
    k = 4*n
    length = 2*n+h
    starts = checks = falling = turn = 0
    for q in range(3,190):
        if q >> v2(q) == 1:
            continue
        for p in range(1,q):
            if gcd(p,q)>1:
                continue
            f = F(p,q)
            I = round(q*rho(f))
            if abs(q*rho(f)-I)>F(1,1 << (h+2)):
                continue
            t = N+(-I*pow(p,-1,q)-N)%q
            z = (p*t+I)//q
            def walk(t,z):
                it = []
                w = 0
                for i in range(k+12):
                    if i<12:
                        it.append(z)
                    a,r = divmod(2*z-1,t+i+1)
                    w = 2*w+a
                    z = r+1
                return it,w
            A,a = walk(t,z)
            B,b = walk(t+q,z+p)
            out = []
            for i in range(12):
                if a >> (k+12-i-length) != b >> (k+12-i-length):
                    break
                cur = F(B[i]-A[i],q)
                x = (a >> (12-i))% (1 << k)
                err = cur.denominator*x-(cur.numerator << k)
                if max(abs(err),abs(err+cur.denominator)) > 4 << (k-n-h):
                    break
                assert cur == (f*(1 << i)) % 1
                assert cur.denominator == q >> min(v2(q),i)
                out.append(cur)
            if len(out)>=2:
                starts += 1
                checks += len(out)-1
                falling += int(v2(q)>0)
                turn += int(0 < v2(q) < len(out)-1)
    print("two trajectories per direction",starts,"shift checks",checks,"even q",falling,"crossing",turn)
    assert checks and turn


if __name__ == "__main__":
    nearby()
    holes()
    code_check()
    real_paths()
    targeted_pairs()
