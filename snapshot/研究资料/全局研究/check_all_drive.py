"""Integer verification of legal and formal backward counts, triple and grid checks."""
from collections import Counter
from random import Random


def phase(s, h):
    a = [0]
    for j in range(h):
        a += [v + ((s-j)<<j) for v in a]
    return Counter(v%(1<<h) for v in a)


def direct(x, s, h, w):
    for i in range(s-h+1, s+1):
        x = (2*x+((w>>(s-i))&1))%i
    return x


def reverse(s,h,w,ends):
    prev = set(ends)
    for j in range(h):
        i = s-j
        e = (w>>j)&1
        card = len(prev)
        prev = {(z+b*i-e)//2 for z in prev for b in [0,1]
                if (z+b*i)%2 == e and 0<=z+b*i-e<=2*(i-2)}
        assert len(prev) <= 2*card
    return prev


def test_preimages():
    rng = Random(77616)
    total = extra = var = 0
    for _ in range(400):
        s = rng.randrange(16,75)
        h = rng.randrange(2,9)
        ends = set(rng.sample(range(s),rng.randrange(1,s)))
        p = phase(s,h)
        p0 = phase(s,h-1)
        d = 1<<h
        B = [p[w]-p0[w%(d//2)] for w in range(d)]
        E = [sum(t*B[(w+j)%d] for w,t in enumerate(B)) for j in range(d)]
        e0 = 0
        b = outside = 0
        for w in range(d):
            formal = sum(p[(w-z)%d] for z in ends)
            formal0 = sum(p0[(w-z)%(d//2)] for z in ends)
            true = reverse(s,h,w,ends)
            assert true == {x for x in range(s-h) if direct(x,s,h,w) in ends}
            assert len(true)<=formal
            b += formal
            outside += formal-len(true)
            e0 += (formal-formal0)**2
            total += 1
            extra += int(len(true)<formal)
        assert b==d*len(ends) and outside<=d*h
        assert e0 == sum(E[(x-z)%d] for x in ends for z in ends)
        var += 1
    print("legal preimage tests",total,"strict loss",extra,"covariances",var)


def test_groups():
    rng = Random(8698)
    trials = 0
    for n in range(3,90):
        for k in range(1,30):
            S = rng.sample(range(n),rng.randrange(1,n+1))
            w = rng.randrange(1<<k)
            groups = Counter(direct(x,n+k,k,w) for x in S)
            loss = len(S)-len(groups)
            assert sum(i*(i-1) for i in groups.values())<=max(groups.values())*loss
            trials += 1
    print("group losses",trials)


def test_grid():
    rng = Random(1798)
    cases = points = success = fail = 0
    for t in range(2,10):
        for _ in range(24):
            # First two zeros handle the two expanded residues.
            w = 0
            # These are exactly the first t positions' integer remainders.
            vals = set()
            for j in range(2<<t):
                v = j
                for a in range(1,t+1):
                    cost = a<<(t-a)
                    if v>=cost:
                        v -= cost
                vals.add(v)
            yes = False
            for i in range(t+1,t+513):
                e = 0 if i<=t+2 else rng.getrandbits(1)
                w = 2*w+e
                if all(2*x+e==i for x in vals):
                    yes = True
                    break
                vals = {2*x+e-i*int(2*x+e>=i) for x in vals}
            success += int(yes)
            fail += int(not yes)
            grid_end = True
            for j in range(2<<t):
                x = (j<<(i-t))+w
                last = None
                for a in range(1,i+1):
                    cost = a<<(i-a)
                    if x>=cost:
                        x -= cost
                        last = a
                grid_end = grid_end and x==0 and last==i
                points += 1
            assert grid_end == yes
            cases += 1
    print("grids",cases,"points",points,"joint ends",success,"open after 512",fail)


if __name__ == "__main__":
    test_preimages()
    test_groups()
    test_grid()
