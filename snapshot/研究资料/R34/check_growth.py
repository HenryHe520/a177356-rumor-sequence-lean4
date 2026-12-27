"""Exact, finite checks for round 34. No third-party dependencies."""
from math import gcd, prod
from itertools import product, combinations_with_replacement
from collections import Counter

def multiply(p,c):
    out=[0]*(len(p)+max(1,c))
    for j,a in enumerate(p):
        out[j+1]+=a
        out[j+c]+=a
    return out

def recover(poly):
    """Recover the multiplicities from one complete endpoint, without n or c."""
    n=sum(poly).bit_length()-1
    assert sum(poly)==1<<n
    K=next(i for i,x in enumerate(poly) if x)
    lead=poly[K]
    one=lead.bit_length()-1
    assert lead==1<<one and all(x%lead==0 for x in poly)
    counts=Counter({0:n-K,1:one})
    p=[x//lead for x in poly[K:]]
    while len(p)>1:
        d=next(i for i in range(1,len(p)) if p[i])
        copies=p[d]
        counts[d+1]+=copies
        for _ in range(copies):
            for j in range(d,len(p)):
                p[j]-=p[j-d]
            assert not any(p[-d:]) and min(p)>=0
            p=p[:-d]
    counts[2]-=counts[0]
    assert p==[1] and min(counts.values())>=0 and sum(counts.values())==n
    return +counts

def histograms():
    total=0
    for n in range(9):
        for c in combinations_with_replacement(range(9),n):
            poly=[1]
            for x in c:poly=multiply(poly,x)
            assert recover(poly)==Counter(c)
            total+=1
    print('endpoint histograms recovered',total)

def full():
    # Explicit subsets of the moving-weight product, including the first factor.
    visits=0
    for u in range(17,112,2):
        z=1
        support=set()
        for m in range(u+1,u+15):
            z=2*z%m
            if not z:break
            if z==2:support.add(m)
            if z!=2 and m-u>7:continue
            target=(u+1)*2**(m-u)-2
            hist=Counter()
            for bits in product((0,1),repeat=m-u+1):
                value=sum(j*2**(m-j)*b for j,b in enumerate(bits,u))
                if value==target:
                    hist[sum(b for j,b in enumerate(bits,u) if j in support)]+=1
            assert bool(hist)==(z==2)
            if hist:
                expected=tagged(u,m)[2]
                assert hist==Counter(dict(enumerate(expected)))
            visits+=1
    print('direct subset expansions',visits)

def tagged(u,end):
    # The mask is read from ordinary residual 2 support, before the tag is applied.
    z=1
    got=[]
    c=0
    Y=[1]
    actual=[]
    checks=0
    W={(u+1)//2:[1]}
    for m in range(u,end+1):
        if m>u:
            old=z
            z=2*z%m
            if not z:break
            if z==1:
                got.append(c)
                Y=multiply(Y,c)
                c=0
            if z==2 and old!=1:c+=1
        mask=any(2*x==2 or 2*x-m==2 for x in W)
        assert mask==(z==2)
        R={}
        for x,p in W.items():
            for bit in (0,1):
                v=2*x-bit*m
                if not 1<=v<=m+1:continue
                a=[0]*int(bit and mask)+p
                if v not in R:R[v]=a
                else:
                    b=R[v]
                    if len(a)>len(b):b.extend([0]*(len(a)-len(b)))
                    for j,w in enumerate(a):b[j]+=w
        W=R
        if mask:
            actual=W[2]
            assert actual==[0]*c+Y
            assert sum(actual)==2**len(got)
            if c==0:
                assert recover(actual)==Counter(got)
                n=len(got)
                C=sum(got)
                val=sum(x<<j for j,x in enumerate(actual))
                assert val==prod((1<<x)+2 for x in got)
                assert 3**n*4**C<=val*3**C<=3**(n+C)*2**C
                assert next(j for j,x in enumerate(Y) if x)==sum(x>0 for x in got)
                assert 2*sum(j*x for j,x in enumerate(Y))==(n+C)*sum(Y)
            checks+=1
    return got,Y,actual,checks

def real():
    count=0
    for u in range(27,1025,4):
        if u%16 in (11,15):count+=tagged(u,16384)[3]
    print('real hits checked for eligible seeds <=1024 through 16384',count)
    for u in (75,127,207,17243,250907):
        c,Y,_,n=tagged(u,1048576)
        print('unit',u,'complete digits',c,'coefficients low to high',Y,
              'value at 2',sum(x<<j for j,x in enumerate(Y)),'hits',n)

def denominators():
    for q in range(3,256,2):
        p=1
        while pow(2,p,q)!=1:p+=1
        w=[]
        for r in range(1,q):
            if gcd(r,q)!=1:continue
            v=r
            code=0
            for j in range(p):
                e=v%2
                code+=e<<j
                v=(v+q*e)//2
            assert v==r and q*code==((1<<p)-1)*r
            w.append(code.bit_count())
        if p%2==0 and pow(2,p//2,q)==q-1:assert min(w)==max(w)==p//2
        if q in (3,5,7,9,11,13,15,17,21,23,31,33,63,127,255):
            print('denominator, period, min ones, max ones',q,p,min(w),max(w))

def carry():
    cases=0
    for q in (1,3,5,7,9,15,17):
        for c in product(range(4),repeat=7):
            M=sum(x<<j for j,x in enumerate(c))
            D=D0=-(q*M)%128 or 128
            a0=(D-1)//q
            H0=max(1,D-q)
            C=E=A=cost=miss=dist=0
            fee=1
            for x in c:
                r=(D-1)%q+1
                a=(D-1)//q
                e=r%2
                assert (D+q*x)%2==0
                D=(D+q*x)//2
                assert D>0 and (D-1)%q+1==(r+q*e)//2
                b=(D-1)//q
                assert x+a==e+2*b
                C+=x
                E+=e
                A+=a
                miss+=x!=e
                dist+=abs(x-e)
                cost+=D>q
                fee*=1+q*max(0,x-1)
                assert C+2*a0==E+A+2*b
                assert dist+3*E+4*b<=3*C+4*a0
                assert miss+2*E+3*b<=2*C+3*a0
                assert miss+(D>q)<=(D0>q)+2*cost
                assert (1<<cost)*max(1,D-q)<=H0*fee
                cases+=1
    print('finite prefixes, adjustments and costs',cases)

if __name__=='__main__':
    histograms()
    denominators()
    carry()
    full()
    real()
    print('PASS tagged product, template and spike checks')
