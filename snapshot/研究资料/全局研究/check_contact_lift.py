"""Check moving a finite dyadic expansion to the first zero at S+H."""
from collections import Counter
from pathlib import Path

def step_dist(i, d):
    return min(2*d, i+2-2*d)

def condition(h, d, center):
    assert d <= center < h-d and h-d >= 4
    a = set(range(1,d//2+2))
    for i in range(d,h+1):
        if i != d:
            a = {step_dist(i, x) for x in a}
        if i == center:
            assert a == {i//2+1} and i%2 == 0
        if h-d <= i < h:
            assert min(a) > 2
    assert a == {2}

def words(h, d, j):
    """All expansions of j/2**d, last bit one at h. Keep the denominator fixed."""
    unit = 1<<d
    states = [(j,0)]
    for i in range(1,h):
        states = [(v,2*a+b) for z,a in states for b in (0,1)
                  if 0 < (v:=2*z-b*i*unit) < (i+2)*unit]
    return [2*a+1 for z,a in states if 2*z == h*unit]

def contact(s, z, h):
    for i in range(1,h+1):
        z = 2*z%(s+i)
        if z <= 2:
            return (i,z)
    return None

def check(h, d, c, full):
    condition(h,d,c)
    modulus = 1<<(d+1)
    low = words(h,d,1)[0] % modulus
    out = Counter()
    lifted = 0
    checked = 0
    for j in range(1,modulus):
        reps = words(h,d,j)
        assert reps and all(a%modulus == low for a in reps)
        q = (-j*pow(low,-1,modulus)) % modulus
        s = q<<(h-d)
        zeros = set()
        for a in reps:
            z = (q*a+j)>>d
            assert 0 < z <= s and z%2 == 0
            assert contact(s,z,h) == (h,0)
            assert contact(s,s+2-z,h) == (h,2)
            zeros.add(z)
        assert len(zeros) == len(reps)
        lifted += len(reps)
        out[len(reps)] += 1
        if full:
            for z in range(2,s+1,2):
                evt = contact(s,z,h)
                target = (h,0) if z in zeros else (h,2) if s+2-z in zeros else None
                assert evt == target
                checked += 1
    if full:
        s = 1<<(h+1)
        for z in range(2,s+1,2):
            assert contact(s,z,h) is None
            checked += 1
    print("H",h,"D",d,"center",c,"suffix",low,"multiplicities",sorted(out.items()),
          "lifts",lifted,"direct",checked)
    return lifted,checked

def projection():
    """Check all even starts and last-one events. No sync condition."""
    n = good = 0
    for u in range(2,12):
        for q in range(1,15):
            s = q<<u
            for x in range(2,s+1,2):
                z,a,f = x,0,0
                for i in range(1,u+10):
                    b,z = divmod(2*z,s+i)
                    a = 2*a+b
                    f = 2*f+b*i
                    n += 1
                    if b and z<=2:
                        assert i>=u and (f+z)%(1<<u)==0
                        j = (f+z)>>u
                        assert 0<j<1<<(i-u+1)
                        assert (q*a+j)==(x<<(i-u))
                        good += 1
                        break
    print("ordinary projection steps",n,"contacts",good)

def centers():
    raw = Path("verify_route.log").read_text(encoding="utf-8-sig").splitlines()
    events = [s.split() for s in raw if s and s[0].isdigit()]
    cs = [0,2] + [int(s[0])-2 for s in events if s[1]=="U"]
    assert len(cs) == 17 and cs[-2:] == [129465909326,212089391806]
    assert events[-1][:2] == ["353617531486","Z"]
    print("centers",cs,"count for 1",1<<(len(cs)-1))
    h,d = 353617531486,1<<34
    assert 44833283432 < cs[-2] < cs[-1] < h-d-1
    print("exponents",h-d,h)

if __name__ == "__main__":
    projection()
    tests = [(6,1,2,True),(14,0,2,True),(14,1,2,True),
             (392,0,234,False),(392,4,234,False),
             (392,8,234,False),(392,11,234,False)]
    print("total lifts and directly enumerated", [sum(a) for a in zip(*(check(*t) for t in tests))])
    centers()
