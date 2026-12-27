"""Small exact checks for the local classification and peak-count lemmas."""
from collections import Counter
from itertools import product
from math import gcd, comb, prod
from random import Random

rng = Random(177356)
records = Counter()

def projection():
    # Digit differences, not pairs of words: {-2,-1,0,1,2}.
    for h in range(1,9):
        q = 1<<h
        for ds in product(range(-2,3),repeat=h):
            if not any(ds):
                continue
            j = next(i for i,d in enumerate(ds) if d)
            u = sum(x<<i for i,x in enumerate(ds))
            v = sum((i*x)<<i for i,x in enumerate(ds))
            d = gcd(q,u)
            count = d if v%d==0 else 0
            assert count <= (2<<j)
            records["word difference"] += 1
            if u==0:
                records["U zero"] += 1
                assert v%q != 0 or j==h-1
            if h<=5:
                assert count == sum((s*u-v)%q==0 for s in range(q))
                records["direct slope enumeration"]+=1

def swaps():
    for h in range(2,9):
        m = 1<<h
        for word in product((-1,0,1),repeat=h):
            n = m + rng.randrange(m)
            a = sum(((n-j)*v)<<j for j,v in enumerate(word))
            for parity in [0,1]:
                spots = [j for j in range(1,h) if j%2==parity and word[j-1:j+1] in [(1,0),(-1,1)]]
                vals = set()
                for bits in product([0,1],repeat=len(spots)):
                    t = list(word)
                    delta = 0
                    for j,x in zip(spots,bits):
                        e = word[j-1:j+1] == (1,0)
                        t[j-1:j+1] = [( -1,1),(1,0)][x]
                        delta += (x-int(e))<<j
                    y = sum(((n-j)*v)<<j for j,v in enumerate(t))
                    assert y == a+delta
                    vals.add(y%m)
                    records["orientation"] += 1
                assert len(vals)==1<<len(spots)
    # Sum of several independent 1/3 spins at each place.  Exact integer masses.
    for ms in product(range(5),repeat=5):
        q = 1<<len(ms)
        w = Counter({0:1})
        for j,m in enumerate(ms):
            v = Counter()
            for u,p in w.items():
                for k in range(m+1):
                    v[(u+(k<<j))%q] += p*comb(m,k)*2**(m-k)
            w=v
        assert sum(w.values())==3**sum(ms)
        assert max(w.values())<=prod((3**m+1)//2 for m in ms)
        records["carry sum"]+=1

def cube(A):
    xs = [0]
    for j in A:
        xs += [x+(1<<j) for x in xs]
    return xs

def scales():
    for _ in range(2500):
        h = rng.randrange(4,13)
        q = 1<<h
        i = rng.randrange(q,2*q)
        j = rng.randrange(q,2*q)
        if i==j:
            continue
        if j>i:
            i,j=j,i
        s = h-((i-j).bit_length()-1)
        b = [(i-j)<<s,q]
        assert q<=b[0]<2*q
        A = {t for t in range(h) if rng.randrange(2)}
        B = {t for t in range(h) if rng.randrange(2)}
        J = {t-s for t in B if t>=s}-A
        labels = [1 if t in A else 2 if t in J else 0 for t in range(h)]
        runs = sum(v!=0 and (t==0 or v!=labels[t-1]) for t,v in enumerate(labels))
        vals = Counter()
        for x in cube(A):
            for y in cube(J):
                z = x+b[0]*y//q
                t = x+i*(y<<s)//q-j*(y<<s)//q
                assert t in (z,z+1)
                vals[z]+=1
        assert max(vals.values())<=5**runs
        records["scaled representations"]+=sum(vals.values())
    for _ in range(3000):
        ps = sorted(set(rng.randrange(1<<24) for _ in range(rng.randrange(2,250))))
        h = []
        size = len(ps)
        while len(ps)>1:
            a,b = ps[0],ps[-1]
            j = (b-a).bit_length()-1
            assert not h or j<h[-1]
            h.append(j)
            left = [z for z in ps if z<=(a+b)//2]
            right = [z for z in ps if z>(a+b)//2]
            ps = max(left,right,key=len)
        assert size<=1<<len(h)
        records["diameter tree"]+=1

if __name__=="__main__":
    projection()
    swaps()
    scales()
    for k,v in sorted(records.items()):
        print(k,v)
    print("finite checks passed")
