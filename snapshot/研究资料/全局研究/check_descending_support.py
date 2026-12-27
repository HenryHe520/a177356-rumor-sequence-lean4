"""Integer cross-checks of the descending chain, source counts and difference kernels."""
from collections import Counter
from itertools import product
from random import Random

def T(b):
    return sum((i+1)<<i for i in range(b.bit_length()) if b>>i&1)

def step(i,x,e):
    y=(2*x+e)%i
    return y if i==1 or y!=i-1 else None

def verify(k):
    D=1<<k
    tr=Counter()
    for b in range(D):
        x,E=divmod(T(b),D)
        assert 0<=x<k
        tr[E,x]+=1
    assert all(v==1 for v in tr.values())
    for E,x in product(range(D),range(k)):
        y=x
        for i in range(k,0,-1):
            y=step(i,y,E>>(i-1)&1)
            if y is None:break
        assert tr[E,x]==(y==0)
    return D*k

def kernel():
    rng=Random(73201)
    count=0
    for h in range(1,8):
        for m in range(4,19):
            # Y at m, last modulus m+1.
            n=m+h
            P=Counter((-m*b-T(b))%(1<<h) for b in range(1<<h))
            for w in range(1<<h):
                end=Counter()
                for z in range(n):
                    for i in range(n,m,-1):
                        z=step(i,z,w>>(i-m-1)&1)
                        if z is None:break
                    if z is not None:end[z]+=1
                assert all(end[y]==P[(y-w)%(1<<h)] for y in range(m))
                count+=m
            for _ in range(8):
                d=rng.randrange(1,4)
                z=rng.sample(range(m),d+1)
                x=[u-z[0] for u in z]
                # Compare inverse actual source lists as a difference counter
                # with formal inverse steps, at two different reference values.
                def inv(actual,ref):
                    A=Counter({(ref,tuple(x)):1})
                    for i in range(m+1,m+h+1):
                        B=Counter()
                        for (t,k),mult in A.items():
                            for bs in product((0,1),repeat=d+1):
                                p=[v+i*(b-bs[0]) for v,b in zip(k,bs)]
                                if any(v&1 for v in p):continue
                                delta=tuple(v//2 for v in p)
                                u=(t+i*bs[0])//2 if actual else 0
                                if actual:
                                    e=(t+i*bs[0])%2
                                    assert all(0<=v+u<i and step(i,v+u,e)==a+t for v,a in zip(delta,k))
                                assert len(set(delta))==d+1 and max(delta)-min(delta)<i
                                B[u,delta]+=mult
                        A=B
                    C=Counter()
                    for (_,k),r in A.items():C[k]+=r
                    return C
                C=inv(False,0)
                assert C==inv(True,-min(x))==inv(True,m-1-max(x))
    return count

def support(hmax):
    # Indicator of all T_h residues. At extension use an entire new
    # h-bit cyclic group and the actual full integer subset sums, by blocks.
    # Compute instead by descending bit weights in a fixed group at each h.
    for h in range(1,hmax+1):
        N=1<<h
        flag=1
        mask=(1<<N)-1
        for j in range(1,h+1):
            d=(j<<(j-1))%N
            if d:flag |= ((flag<<d)&mask)|(flag>>(N-d))
        c=flag.bit_count()
        if h<=14:assert c==len({T(b)%N for b in range(N)})
        print(h,c,round(c*h/N,7),flush=True)

def half(k):
    l=k//2
    A=Counter({tuple(range(k)):1})
    for i in range(k,l,-1):
        B=Counter()
        for xs,p in A.items():
            for e in (0,1):
                ys={y for x in xs if (y:=step(i,x,e)) is not None}
                B[tuple(sorted(ys))]+=p
        A=B
    r=Counter()
    for xs,p in A.items():r[len(xs)]+=p
    assert sum(r.values())==1<<(k-l)
    print('half',k,len(A),max(r),round(sum(x*p for x,p in r.items())/(1<<(k-l)),7),flush=True)

if __name__=='__main__':
    print('terminal pairs',sum(verify(k) for k in range(1,14)))
    print('reverse source cells',kernel())
    print('h T_support h*support/2**h')
    support(25)
    for k in (8,12,16,20,24,28,32,36,40,48):
        half(k)
    print('OK')
