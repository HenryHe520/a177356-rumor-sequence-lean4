"""Exact tests for integer paths in -a*m .. (1+b)*m+2."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, lcm
import networkx as nx


def orbit(x):
    out = []
    while x not in out:
        out.append(x)
        x = 2*x % 1
    return out[out.index(x):]


def admissible(a, b, X, Y):
    return (-a <= X <= 1+b and (X != -a or Y >= 0)
            and (X != 1+b or Y <= 2) and (X,Y) not in ((0,0),(1,2)))


@lru_cache(None)
def lifts(p, q, b):
    P = orbit(F(p,q))
    d = len(P)
    assert P[0] == F(p,q)
    R = [x if x <= b else x-1 for x in P]
    G = sum((r*(1 << (d-j)) for j,r in enumerate(R)), F(0))/(2**d-1)
    seq = []
    t = lcm(d,q)
    for i in range(t):
        k = i%d
        T = (-i*P[k]-G)%1
        assert T
        seq.append((R[k],G,T))
        G = 2*G-2*R[k]
    out = []
    for i,(r,g,T) in enumerate(seq):
        u = 2*seq[i-1][2]
        assert u%1 == T
        X,Y = r+int(u),g+u
        assert (i*X+Y).denominator==1
        out.append((X,Y))
    for (x,y),(X,Y) in zip(out,out[1:]+out[:1]):
        assert Y==2*(y-x) and (2*x-X).denominator==1
    return tuple(out)


def test_orbit(P, a, b):
    if not P or min(P)==0 or any(b<x<1-a for x in P):
        return False
    return any(all(admissible(a,b,X,Y) for X,Y in lifts(x.numerator,x.denominator,b))
               for x in P)


def finite_test(a, b):
    """True iff a valid periodic quotient word exists, no extra digit restrictions."""
    if max(a,b)>F(1,2) or min(a,b)>=F(1,3):
        return True
    cuts = {F(0),F(1,2),F(1)}
    for x in (b,1-a):
        while x not in cuts:
            cuts.add(x)
            x = 2*x % 1
    marked = set()
    for x in cuts:
        if x not in marked:
            P = orbit(x)
            if test_orbit(P,a,b):
                return True
            marked.update(P)
    ca = sorted(cuts)
    nodes = [(x,y) for x,y in zip(ca,ca[1:]) if y<=b or x>=1-a]
    graph = nx.DiGraph()
    for (x,y),(u,v) in product(nodes,repeat=2):
        k = int(2*x)
        if 2*x-k<=u and v<=2*y-k:
            graph.add_edge((x,y),(u,v))
    for comp in nx.strongly_connected_components(graph):
        H = graph.subgraph(comp)
        if max(v for _,v in H.out_degree())>1:
            return True
        r = next(iter(comp))
        if not H.out_degree(r):
            continue
        X = 0
        cur = r
        for _ in comp:
            X = 2*X+int(2*cur[0])
            cur = next(H.successors(cur))
        assert cur==r
        x = F(X,2**len(comp)-1)
        assert r[0]<=x<=r[1]
        if r[0]<x<r[1]:
            assert test_orbit(orbit(x),a,b)
            return True
    return False


def graph_q(q,a,b):
    """Independent direct test using only numerator states E,I and their transitions."""
    L = -int(a*q)
    U = q+int(b*q)
    G = nx.DiGraph()
    for E in range(L,U+1):
        if gcd(E,q)>1:
            continue
        low = 0 if E==-a*q else 2*L
        high = 2*q if E==(1+b)*q else 2*U
        for J in range(low,high+1):
            J2 = 2*J-2*E
            if not 2*L<=J2<=2*U:
                continue
            for E2 in range(L+(2*E-L)%q,U+1,q):
                G.add_edge((E,J),(E2,J2))
    return not nx.is_directed_acyclic_graph(G)


def formula_q(q,a,b):
    done = set()
    for p in range(1,q):
        if gcd(p,q)>1 or F(p,q) in done:
            continue
        P = orbit(F(p,q))
        done.update(P)
        if test_orbit(P,a,b):
            return True
    return False

def check_quadratic():
    from random import Random
    rng=Random(201)
    count = 0
    def data(seq):
        x=y=c=F(0)
        for b in reversed(seq):
            x = (x+b)/2
            y = x+y/2
            c = x*x+F(b,2)+c/4
        return x,y,c
    for _ in range(1500):
        i = rng.randrange(30,20000)
        m = i+rng.randrange(1,5000)
        u = m-i
        d = rng.randrange(1,42)
        base = [rng.randrange(-2,4) for _ in range(d)]
        seq = [base+[rng.randrange(-2,4) for _ in range(7)] for _ in range(2)]
        (x,y,c),(X,Y,C) = map(data,seq)
        z,Z = i*x+y,m*X+Y
        v = Z-z
        s,S = 2*z*x-i*x*x-c,2*Z*X-m*X*X-C
        b = base[0]
        q,_,t = data(seq[0][1:])
        nextS = 2*(2*z-(i+1)*b)*q-(i+1)*q*q-t
        assert 4*s-nextS == 4*z*b-(i+1)*b*b-2*b
        delta = C-c-(y+Y)*(X-x)
        assert v*v-u*(S-s)-(v-u*X)*(v-u*x) == u*delta
        assert abs(delta)*4**d<=128
        count += 1
    print("algebraic tests",count)


def main():
    a=b=F(1,3)
    w = lifts(1,3,b)
    assert tuple((int(3*x),int(3*y)) for x,y in w)==(
        (4,6),(2,4),(4,4),(-1,0),(1,2),(-1,2))
    for m in range(12,10000):
        X,Y = w[m%6]
        z = m*X+Y
        U,V = w[(m-1)%6]
        assert z.denominator==1 and -a*m<=z<=(1+b)*m+2 and z not in (0,m+2)
        assert (2*((m-1)*U+V)-z)%m==0
    print("period",w,"checked 9988 layers")
    assert not finite_test(F(3,7),F(2,7))
    assert finite_test(F(3,7)+F(1,700),F(2,7)+F(1,700))
    for d in range(2,12):
        q = 2**d-1
        assert test_orbit(orbit(F(1,q)),F(0),F(2**(d-1)+1,q))
    print("q=7 closed and enlarged intervals, one-sided periods 2..11 passed")
    grid = [F(i,12) for i in range(7)] + [F(i,7) for i in range(1,4)]
    cnt = matched = yes = 0
    for a,b in product(grid,repeat=2):
        if a+b>=1:
            continue
        answer = finite_test(a,b)
        assert answer == finite_test(b,a)
        if a+b<=F(2,3):
            assert answer==(a==b==F(1,3))
        if answer:
            yes += 1
        for q in (3,5,7,9,11,13,15,17):
            found = formula_q(q,a,b)
            assert found == graph_q(q,a,b), (a,b,q)
            assert not found or answer
            cnt += 1
            matched += int(found)
    print("band grid",len(grid)**2-1,"periodic",yes,"odd denominator comparisons",cnt,
          "positive",matched)
    check_quadratic()
if __name__=="__main__":
    main()
