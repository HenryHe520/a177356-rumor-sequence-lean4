"""Finite certificate. Positions are even layers. Integer bitsets represent residue sets."""
from itertools import product
from collections import Counter

# Length of the signed covering step starting at t, as a function of v2(t+2).
short=[2,2,4,4,8,12,8,12,12,12,16,16,16,16,16,20,20,20,24,24,24,24]
# The next table uses two separated low words, not a large bitset.
cases=[
    (23,26,18,26,4),   # v range, earlier layer l, chosen layer d, final step a
    (27,30,18,30,2),
    (31,36,26,38,8),
    (37,42,26,42,4),
    (43,46,26,46,2),
    (47,50,38,50,4),
    (51,54,38,54,2),
    (55,58,38,58,4),
    (59,62,38,62,2),
    (63,64,46,78,2),
]
# In the first case below, the layer 38 has no direct 2-step cover from 36.
chain=[0,2,4,6,10,12,14,18,20,22,26,28,30,38,42,44,46,50,52,54,58,60,62,74,76,78]

def valuation(x):
    return (x&-x).bit_length()-1

def covers(t,h):
    # Signed T modulo 2**h. Progressively add all three translations.
    size=1<<h
    M=(1<<size)-1
    p=1
    for i in range(h):
        u=(((t+h-i)<<i)//2)%size
        if not u:continue
        r=size-u
        p |= ((p<<u)&M)|(p>>r)|((p<<r)&M)|(p>>u)
        if p==M:return True
    return p==M

def gap(n,bound):
    # Deficit from the maximum. Work without dividing by 2 until the end.
    M=2*bound+1
    mask=(1<<M)-1
    w=1
    for i in range(1,n+1):
        u=i<<(n-i)
        if u<M:
            w=(w|(w<<u)|(w<<(2*u)))&mask
    evens=((1<<(M+1))-1)//3
    return ((evens&~w).bit_length()+1)//2

def alternatives(d,h,b):
    G=[set() for _ in range(1<<h)]
    for w in product((-1,0,1),repeat=h):
        D=sum(u<<i for i,u in enumerate(w))
        T=sum(((d-i)*u)<<i for i,u in enumerate(w))//2
        G[T%(1<<h)].add(D%(1<<b))
    return min(map(len,G))

def certificate():
    for v,h in enumerate(short,1):
        classes=1<<max(h-v,0)
        for i in range(classes):
            t=((2*i+1)<<v)-2
            assert covers(t,h),(t,h)
        print('nu',v,'h',h,'classes',classes,flush=True)

    G={0:0}
    for t,n in zip(chain,chain[1:]):
        assert covers(t,n-t)
        if n<=62:
            bound=min((1<<n)-(n+2)//2,(G[t]+t+2)<<(n-t))
            G[n]=gap(n,bound)
            print('fringe',n,'scanned',bound,'gap',G[n], 'power', n-(G[n]+n+1).bit_length()-2,flush=True)
    for lo,hi,l,d,a in cases:
        assert d-a in chain and l in chain and l<=d-a and d in chain
        assert lo>=l+3 and hi<=d
        assert 2**(lo-1)>=(2*G[l]+2*l+4)*2**(d-l)
        u=alternatives(d,a,min(a,d-hi+3))
        assert u>=2,(d,a,d-hi+3,u)
        print('lift',lo,hi,l,d,a,'min choices',u,flush=True)
    assert G[62]==408110
    assert (G[62]+64)*(1<<43)<=(1<<62)
    for d in [2,6,10,14]:
        assert alternatives(d,2,2)>=2
    print('two-bit endings covered')

    # Starting at a paired point congruent to 6 mod 8. For v<=26 return
    # to such a point before or at distance 32. The last step is length 2.
    for v in range(3,27):
        t=(1<<v)-2
        s=t
        pattern=[]
        while True:
            r=valuation(s+2)
            h=short[r-1] if r<=22 else 28
            if s!=t:
                # From t+2=odd*2^v, the later valuation is fixed until wrap.
                assert r<v
            pattern.append(h)
            s+=h
            assert s-t<=32,(v,pattern)
            if s%8==6 and h==2:break
        print('paired gap',v,s-t,pattern,flush=True)
    print('certified v through', (1<<27)-2)

if __name__=='__main__':
    certificate()
