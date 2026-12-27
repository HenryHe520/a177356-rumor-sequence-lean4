"""Residue supports, direct initial values, and lists on neighboring layers."""
from random import Random
from collections import Counter
from check_gap_condition import weights


def hist(l):
    q=1<<l
    w=weights(l)
    a=[0]*q
    for x in range(1,q,2):
        a[w[x]*pow(x,-1,q)%q]+=1
    return a


def odd(s,j,end=0):
    # Reverse the last one digit, then either 0 or 1 at each earlier step.
    if (s+end)&1:return 0
    vals=[(s+end)//2]
    for i in range(1,j):
        vals=[x//2 for c in vals for x in (c,c+s-i) if x%2==0]
        if not vals:return 0
    return len(vals)


def test_support():
    f=[None]+[hist(i) for i in range(1,15)]
    for d in range(1,15):
        D=1<<d
        assert sum(f[d])==D//2
        if d>1:
            assert [a+b for a,b in zip(f[d][:D//2],f[d][D//2:])]==[2*x for x in f[d-1]]
        for s in range(D):
            assert f[d][s]==odd(s,d)
    A={s for s in range(32) if f[5][s]}
    B={t for t in range(0,32,2) if all(not odd(t+i,i+1,1<<i) for i in [2,4])}
    assert A=={0,6,8,14,22,24,30} and B=={6,14,22,28,30}
    print("mod 32 valid targets",sorted(A),"T after 4",sorted(B))
    D=set(range(0,32,2))-{(x-t)%32 for x in A for t in B}
    assert D=={6,14,20,22,30}
    print("forbidden even steps after 4",sorted(D))
    for d in (5,7,9,11,13):
        v=f[d]
        n=1<<d
        # Exclusion of shifted supports, computed via support under the actual measure.
        print("l",d,"support",sum(x>0 for x in v),"wrong-shift max overlap per valuation",
              *[round(max(sum(v[s] for s in range(n) if v[(s+a)%n]) for a in range(1<<k,n,2<<k))/(n//2),4)
                for k in range(3)])


def check_real():
    starts=0
    for h in range(2,9):
        for g in (0,1,2):
            for y in (1,2,3):
                t=2*(1<<h)*(y+(1<<g))+h+g
                counts=Counter()
                for u in range(1,t-g+1):
                    z=u
                    for m in range(t-g+1,t+1):z=2*z%m
                    if z==y:continue
                    for j in range(1,h+1):
                        z=2*z%(t+j)
                        if z==y<<j:
                            counts[j]+=1
                            break
                starts+=t-g
                for j in range(1,h+1):
                    assert counts[j]==odd(t+j,j+g,y<<j)
                    if counts[j]:
                        for l in range(1,j+1):assert odd(t+j,l)
    print("direct starts", starts)


def check_alignment():
    rng=Random(2555)
    h=128
    q=1<<9
    v=hist(9)
    n=1500
    matched=[0]*3
    total=0
    incompatible=[0,0]
    all_match=0
    for _ in range(n):
        t=rng.getrandbits(h+4)
        # Logarithmic observation window, shifted starts at t and t+2.
        row0=set(j for j in range(12,h+1) if odd(t+j,j))
        row1=set(j for j in range(10,h+3) if odd(t+2+j,j))
        for j in row0:assert v[(t+j)%q]
        total+=len(row0)
        for k,a in enumerate((0,2,4)):
            matched[k]+=sum((j-a) in row1 for j in row0)
        yes={j+2 for j in row1 if 12<=j+2<=h}
        assert row0<=yes
        all_match+=row0==yes
        for k in range(2):
            incompatible[k]+=sum(v[(t+j+(1<<k))%q]==0 for j in row0)
    print("sampled rows",n,"H",h,"hits",total,"matched using shifts 0 2 4",*matched)
    print("exactly equal sets after alignment",all_match,"eliminations for errors +1,+2",*incompatible)


if __name__=='__main__':
    test_support()
    check_real()
    check_alignment()
