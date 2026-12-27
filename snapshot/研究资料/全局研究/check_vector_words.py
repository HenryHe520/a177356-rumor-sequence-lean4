"""Integer checks for the coupled digit equations and genuine paths. No asymptotic tests."""
from math import comb
import random
from collections import defaultdict
import numpy as np


def W(x):
    return sum(i * (x & (1 << i)) for i in range(x.bit_length()))


def matrix_check(rng):
    n = 0
    for dim in (2, 3, 4):
        for h in range(1, 16):
            N = 1 << h
            for _ in range(300):
                a = rng.randrange(N)
                A = [[rng.randrange(N) for j in range(dim)] for i in range(dim)]
                v = rng.randrange(4)
                x = [rng.randrange(N) for i in range(dim)]
                y = [rng.randrange(N) for i in range(dim)]
                if x == y:
                    continue
                j = min(((p ^ q) & -(p ^ q)).bit_length()-1 for p, q in zip(x,y) if p != q)
                M = 1 << (h-j)
                u = [p >> j for p in x]
                w = [p >> j for p in y]
                d = [p-q for p,q in zip(u,w)]
                r = next(i for i in range(dim) if d[i] & 1)
                lhs = [((W(s)-W(t)) << v)-sum(c*b for c,b in zip(row,d))
                       for s,t,row in zip(u,w,A)]
                param = lhs[r] * pow(d[r], -1, M) % M
                elim = (((a-j) << v) - param) % M == 0 and all(
                        (p-param*q)%M == 0 for p,q in zip(lhs,d))
                real = all(( ((W(s)-W(t)-a*(s-t)) << v) -
                               sum(c*(p-q) for c,p,q in zip(row,x,y))) % N == 0
                           for s,t,row in zip(x,y,A))
                assert real == elim
                n += 1
    return n


def to_poly(P, y, L):
    # Coefficients of P(y+2^L X) in two variables.
    R = defaultdict(int)
    for (i,j),c in P.items():
        for u in range(i+1):
            for v in range(j+1):
                R[u,v] += ((c*comb(i,u)*comb(j,v)*y[0]**(i-u)*y[1]**(j-v)) << (L*(u+v)))
    R.pop((0,0),None)
    t = min((v & -v).bit_length()-1 for v in R.values() if v)
    return {a:b>>t for a,b in R.items() if b}, t


def degree(P):
    return max(sum(a) for a,c in P.items() if c & 1)


def block_check(rng):
    trials = guard = drop = 0
    for _ in range(800):
        D = rng.randrange(2,7)
        L = rng.randrange(1,7)
        P = {(i,D-i): rng.randrange(1,64) for i in range(D+1)}
        P[0,D] |= 1
        prev = 0
        for step in range(7):
            y = [0,0] if step < 3 else [rng.randrange(1 << L) for i in (0,1)]
            Q,t = to_poly(P,y,L)
            d,e = degree(P),degree(Q)
            assert L <= t <= L*d and e <= d
            if d == e:
                assert t == d*L
                assert all(c % (1<<L) == 0 for a,c in Q.items() if sum(a)>d)
                if d == prev and d>1:
                    for i in range(d):
                        j = d-1-i
                        v = P.get((i,j),0)+(i+1)*P.get((i+1,j),0)*y[0]+(j+1)*P.get((i,j+1),0)*y[1]
                        assert v % (1<<L) == 0
                    guard += 1
            else:
                drop += 1
            prev,P=d,Q
            trials += 1
    return trials,guard,drop


def physical(h,q,c,rep):
    N = 1<<h
    M = q*N+c
    z = np.arange(1,M+1,dtype=np.int64)
    zs,ws,es=[],[],[]
    for i in range(4):
        S = M+i*h
        zs.append(z)
        x = np.zeros_like(z)
        v = np.zeros_like(z)
        for j in range(1,h+1):
            b = (2*z-rep)//(S+j)
            z = 2*z-(S+j)*b
            x = 2*x+b
            v = 2*v+(h-j)*b
        E = zs[-1]-q*x
        assert np.abs(E).max() <= abs(c)+4*h+3+q+(abs(c)+4*h+1)//N
        assert np.array_equal(N*zs[-1],(S+h)*x-v+z)
        if i:
            assert np.all((w-S*ws[-1]-q*x-E)%N == 0)
        ws.append(x)
        es.append(E)
        w = v
    def counts(x):
        return np.bincount(x % N,minlength=N)
    def observations(a):
        x,y,z,t = a
        return [counts(p).max() for p in (x+2*y+4*z+8*t, y-z+2*t,
                    (x+y-z)**2, x*z-y*t)]
    assert counts(zs[0]**2)[0] == M//(1<<((h+1)//2))
    return M,observations(zs)+observations(ws)


if __name__ == '__main__':
    rng = random.Random(177356)
    print('matrix collision reductions',matrix_check(rng))
    print('Taylor block checks, stable higher degree, degree drops',*block_check(rng))
    total=0
    print('h, maximum counts Z then X: x+2y+4z+8t, y-z+2t, (x+y-z)^2, xz-yt')
    for h in range(4,19):
        for q,c in ((1,0),(1,-3),(3,5)):
            for rep in (0,1):
                n,obs = physical(h,q,c,rep)
                total += n
                if (q,c,rep) == (1,0,0):
                    print(h,*obs)
    print('paths checked',total)
