"""Independent integer tests for the switching cubes."""
from itertools import product
from collections import Counter
from random import Random

def sensitivity():
    counts = Counter()
    for m in range(1,5):
        population = 1<<m
        even = sum(1<<i for i in range(population) if not i.bit_count()&1)
        for truth in range(1<<population):
            if 2*(truth&even).bit_count() == truth.bit_count():
                continue
            counts[m] += 1
            best = max(sum(1 & ((truth >> (i^(1<<j))) ^ (truth >> i))
                           for j in range(m)) for i in range(population))
            assert best**2 >= m
    print('nonzero top differences for dimensions 1..4',list(counts.values()))

def check_selectors(slots, Q):
    h = max(slots)
    rng = Random(213)
    n = changed = 0
    for k in range(1,4):
        for signs in product([-1,1], repeat=k):
            for u in range(Q):
                t = Q*(rng.randrange(1<<130,1<<131)<<h)-h
                D = [1<<(h-a+1) for a in slots[:k]]
                S = [sgn*((t+a)>>a) for a,sgn in zip(slots,signs)]
                assert all((t+a)%(Q<<a)==0 for a in slots)
                P = {a-i for a,sgn in zip(slots,signs) if sgn<0 for i in [0,1]}
                W = sum((t+a)<<(h-a) for a in P)
                x0 = (W+t//2)>>h
                x = x0 + (u-x0)%Q
                w = (x<<h)-W
                assert 5*w>2*(t+h) and 5*w<3*(t+h)
                for c in product([0,1,2], repeat=k):
                    z = x+sum(d*y for d,y in zip(c,S))
                    assert 0<z<t and z%Q==u
                    for i in range(1,h+1):
                        z = 2*z%(t+i)
                        assert z
                    assert z == w+sum(d*sgn for d,sgn,e in zip(D,signs,c) if e==2)
                    n += 1
                    changed += z!=w
    print('slots',slots,'mod',Q,'signed selector paths',n,'changed',changed)

def blocks(k,L,walk):
    b = [(2<<i)-2 for i in range(1,k+1)]
    a = [d-i for i,d in enumerate(b,1)]
    h = b[-1]
    r = (1<<h)-h
    digits = {l for start,end in zip(a,b) for l in range(start+1,end+1)}
    B = sum(i<<(h-i) for i in digits)
    X = sum(1<<(h-i) for i in digits)
    w = (1<<(h+L+3))-B
    if walk:
        M = w<<r
        t = M-(1<<h)
        x = (t>>h)*X+(1<<(L+3))
    reached = set()
    for c in product([0,1,2],repeat=k):
        prefix = X+sum(e<<(h-d) for e,d in zip(c,b))
        assert 0<prefix<(1<<h) and prefix not in reached
        reached.add(prefix)
        delta = sum(d<<(h-d) for d,e in zip(b,c) if e==2)
        actual = sum(j<<(h-j) for j in range(1,h+1) if prefix>>(h-j)&1)
        assert actual-B == delta
        assert ((delta+2)<<L) < w//2
        if not walk:
            continue
        z = x+sum(e*(t>>d) for e,d in zip(c,b))
        assert 0<z<t
        for i in range(1,h+1):
            z = 2*z%(t+i)
            assert z
        assert z==w-delta
        for i in range(t+h+1,M+1):
            z = 2*z%i
            assert z or i==M
        assert z==((-delta<<r)%M)
        assert (z>0)==(2 in c)
        for i in range(M+1,M+L+1):
            z = 2*z%i
            assert (z>0)==(2 in c)
    print('walk' if walk else 'prefix-only','k',k,'h',h,'L',L,'words',len(reached))
    if walk and k<=2:
        print('t M x',t,M,x,'offsets',[t>>d for d in b])

if __name__=='__main__':
    sensitivity()
    check_selectors([2,6,70],1)
    check_selectors([2,10,2058],2)
    for k in range(1,4):
        blocks(k,1,True)
        blocks(k,100,True)
    for k in range(4,10):
        blocks(k,150,False)
