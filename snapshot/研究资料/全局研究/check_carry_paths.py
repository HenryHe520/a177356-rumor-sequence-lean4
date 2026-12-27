"""Exact comparison to reverse enumeration; no signed-digit assumptions in brute()."""
from collections import Counter
from random import Random


def W(x):
    return sum(i*(x & (1<<i)) for i in range(x.bit_length()))


def signword(x,w,k):
    diff=w-W(x)
    if diff<0 or diff%2 or diff>=1<<k:
        return
    c=diff//2
    if (c^(c<<1)) & ~(x^(c<<1)):
        return
    return tuple(((x>>i)&1)+(((c<<1)>>i)&1)-2*((c>>i)&1) for i in reversed(range(k)))


def high(r,b):
    l=r.bit_length()
    y=(1<<l)+b*r-W(r)
    if y<0 or y%2 or y>=1<<l:
        return False
    c=(1<<(l-1)) | (y//2)
    return ((c^(c<<1)) & ~(r^(c<<1)) & ((1<<l)-1))==0


def predict(r,b,k,p,validate=True):
    M=1<<k
    t=M-k+b
    l=r.bit_length()
    assert 64*(k+abs(b)+p+4)*(r<<p)<M
    if b>=l-1:
        candidates=[(0,r,b*r)]
    elif b in (l-2,l-3):
        candidates=[(i,(r<<i)+1,M+(b+i)*((r<<i)+1)) for i in range(p+1)]
    else:
        candidates=[]
    for j,x,w in candidates:
        eta=signword(x,w,k)
        if j>=4+2*(l+1).bit_length():
            v=b+j+2
            assert (eta is not None)==(v&(v-1)==0 and high(r,b))
        if eta is None:
            continue
        word=(0,)*j+eta+(0,)*(p-j)
        if validate:
            d=r
            death=None
            flips=0
            for u,s in enumerate(word,1):
                y=2*d-s*(t+u)
                assert abs(y)<t+u
                flips+=int(y*d<0)
                if y==0 and death is None:
                    death=u
                d=y
            assert d==0 and death==k+j+1-(x&-x).bit_length()
            signs=[a for a in word if a]
            assert flips==sum(a!=c for a,c in zip(signs,signs[1:]))
            assert (flips==0)==(r==1<<(l-1) and b==l-1)
            if j:
                z=(b+j+2)% (1<<j)
                assert z==0 or (z%2==0 and z&(z-1)==0)
        yield word


def brute(k,b,p,rmax):
    t=(1<<k)-k+b
    stack=[(0,())]
    while stack:
        d,word=stack.pop()
        m=t+k+p-len(word)
        if t==m:
            if 1<=d<=rmax:
                yield d,word
            continue
        for s in (-1,0,1):
            a=d+m*s
            if a%2==0 and abs(a//2)<m-1:
                stack.append((a//2,(s,)+word))


def compare():
    cases=Counter()
    regimes=Counter()
    rng=Random(177356)
    for k in range(11,21):
        for p in sorted(set((0, max(0,k-13), max(0,(k-11)//2)))):
            for b in range(-4,14):
                rmax=((1<<k)-1)//(64*(k+abs(b)+p+4)*(1<<p))
                if not rmax or k+p>23:
                    continue
                want=set(brute(k,b,p,rmax))
                got={(r,w) for r in range(1,rmax+1) for w in predict(r,b,k,p)}
                assert got==want, (k,p,b,want^got)
                cases.update({"settings": 1,"starts":rmax,"paths":len(got)})
                regimes.update(b-r.bit_length() for r,w in got)
    print("reverse DFS", dict(cases), "b-l",sorted(regimes.items()))
    counts=Counter()
    for _ in range(1800):
        l=rng.randint(1,20)
        r=rng.randrange(1<<(l-1),1<<l)
        b=l+rng.choice((-3,-2,-1,0,1,2,3,5))
        k=rng.choice((128,256,512))
        p=rng.randint(32,k-50)
        counts[len(list(predict(r,b,k,p)))]+=1
    print("long tests, number of paths per start", sorted(counts.items()))
    for b in (-1,-2):
        ends=[max(i for i,v in enumerate(w,1) if v)
              for w in predict(1,b,1024,900)]
        print("k=1024 p=900 r=1 b=",b,"first zero times",ends)


if __name__=="__main__":
    compare()
