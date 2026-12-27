"""Finite input to the signed first-meeting induction.  All arithmetic exact."""
from signed_defect import defects,initial

def digits(i):
    return [(i*a+(2*i-1)*b,a+2*b) for a in (-1,0,1) for b in (-1,0,1)]

def radius(t):
    # For each set of possible carries keep the least already-read base-4 suffix.
    row={(0,):0}
    mx=0
    for i in range(t,0,-1):
        nxt={}
        D=[x for x,w in digits(i)]
        for state,z in row.items():
            a=[set() for _ in range(4)]
            for w in state:
                for d in D:a[(d-w)%4].add((w-d+3)//4)
            for b,y in enumerate(a):
                key=tuple(sorted(y))
                p=z+(b<<(2*(t-i)))
                if p<nxt.get(key,4**t):nxt[key]=p
        row=nxt
        mx=max(mx,len(nxt))
    m=min((v for s,v in row.items() if 0 not in s),default=4**t)
    return m,mx

def small():
    # Exact first-deletion sets at small depths, using the old recursion.
    for k,row in defects(23):
        b=min(((x&-x).bit_length()-1 if x else 2*k) for x in row)
        assert b>=2*k-4
        if k==3:assert b>=4
        new=initial(k,row)
        assert new in [[],[2*k+(4<<2*k)]]
        print('base', k, b, new,flush=True)

    vals={0}
    for i in range(1,8):
        vals={4*v+d for v in vals for d,_ in digits(i)}
        m=next(z for z in range(4**i+1) if z not in vals)
        assert radius(i)[0]==m
    for r in range(4):
        xs=[w for d,w in digits(3) if d%4==r]
        assert len(set(x%4 for x in xs))>=2
        print('pair for 3 mod 4:',r,xs,flush=True)

def induction():
    for k,J,U in [(24,13,12),(33,21,18),(1025,77,120)]:
        assert 2*k-U-2>=2*J+2
        assert U<=2*J
        assert k-U//2>J
        m,mx=radius(J)
        # Normalized width condition for the high digits.
        assert (4**J-m+1+J+1)*(2**(U+1))<4**J
        assert (3*k+1)*(2**(U+1))<4**k
        print('prefix',J,'max states',mx,'first missing',m,
              'margin deficit from 4^J',4**J-m,flush=True)
    for k in range(24,1025):
        U=12 if k<33 else 18
        I=list(range(k-U//2,k))
        good=[v for v in I if v%4==3 and v%16!=3]
        assert good
    ids=[i for i in range(7,59,4) if i%16!=3]
    assert len(ids)==10
    assert min(sum(v%4==3 and v%16!=3 for v in range(s,s+60)) for s in range(16))==11
    assert 2*59-18==100
    print('other possible obstruction indices',ids,flush=True)
    print('K = 2^100.  First-deletion depths through 2*K+3.')
if __name__=='__main__':
    assert __debug__
    small()
    induction()
