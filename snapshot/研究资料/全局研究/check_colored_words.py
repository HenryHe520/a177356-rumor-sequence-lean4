"""Exact checks and size-biased Monte Carlo for the colored multiplicity law."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import sqrt
from random import Random
import sys
from statistics import mean, stdev


def F(s,x):
    return sum((s-i) << i for i in range(x.bit_length()) if (x >> i)&1)


def matching(s,h,x):
    # carry is (F_s(y_low)-F_s(x_low))/2**i.  At an even coefficient
    # a surviving carry gives two children, at an odd one exactly one.
    live=[(0,0)]
    for i in range(h):
        a=s-i
        one=1<<i
        ax=a if x&one else 0
        if a&1:
            live=[((c+a-ax)>>1,y+one) if (c-ax)&1 else ((c-ax)>>1,y)
                  for c,y in live]
        else:
            live=[((c+d)>>1,y+e) for c,y in live if not c&1
                  for d,e in ((-ax,0),(a-ax,one))]
    return [y for c,y in live]


def exact():
    tables=rows=checks=0
    for h in range(1,8):
        Q=1<<h
        M=2*Q
        # m is the reverse depth at the end of the observed block.
        results=Counter()
        params=[(m,w) for m in range(1,h+1) for w in range(1,min(3,m)+1)]
        for s in range(Q):
            occ=defaultdict(list)
            for x in range(Q):
                occ[F(s,x)%Q].append(x)
            for xs in occ.values():
                for x in xs:
                    assert sorted(matching(s,h,x))==xs
                    checks+=1
                for m,w in params:
                    B=1<<w
                    bins=Counter((x>>(m-w))%B for x in xs)
                    results[m,w]+=sum((B*bins[i]-len(xs))**2 for i in range(B))
            tables+=1
            t=3*Q+s-h
            S=t+h
            # The interior z=1,...,2Q has two exact copies of every class.
            row=defaultdict(list)
            for r in range(1,t+1):
                x=0;z=r
                for i in range(t+1,S+1):
                    bit,z=divmod(2*z,i)
                    x=2*x+bit
                if 1<=z<=M:
                    row[z].append(x)
            for z in range(1,M+1):
                assert row[z]==occ[-z%Q]
            rows+=1
        for m,w in params:
            B=1<<w
            expected=1-Fraction(2+w,2*B)+Fraction((h-m)*(B-1),2*B)
            assert Fraction(results[m,w],Q*Q*B*B)==expected
    print("Exact checks: complete phases",tables,"ordinary rows",rows,
          "planted histories",checks,flush=True)


def estimate(h,n,rng):
    params=[(d,w) for d in (0,.25,.5,.75,1) for w in (1,2,4)]
    a={key:[] for key in params}
    for _ in range(n):
        s,x=rng.getrandbits(h),rng.getrandbits(h)
        xs=matching(s,h,x)
        assert x in xs
        for d,w in params:
            B=1<<w
            k=round((1-d)*(h-w))
            c=Counter((y>>k)%B for y in xs)
            delta=sum(abs(B*c[j]-len(xs)) for j in range(B))/(2*B*len(xs))
            a[d,w].append(delta)
    for d,w in params:
        B=1<<w
        limit=(B-1)*sqrt(d/(d*(B-2)**2+4*(B-1)))
        r=a[d,w]
        print("%4d %6d  %4.2f %2d  %.6f %.6f   %.6f"%(h,n,d,w,mean(r),stdev(r)/sqrt(n),limit),flush=True)


if __name__=='__main__':
    exact()
    print("Monte Carlo: uniform s and planted x. d rounded using fraction of steps outside block.")
    print("   H      n     d  w     TV     std.err    limit",flush=True)
    rng=Random(2512202607)
    for h,n in [(32,25000),(128,12000),(512,3000)]:
        estimate(h,n if '--quick' not in sys.argv else 30,rng)
