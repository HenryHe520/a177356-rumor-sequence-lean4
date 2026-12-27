"""Integer and rational tests for the two kernels, pruning and exact weights. No fit."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, chain
from math import prod, log2
from random import Random

Alphabet = (-1, 0, 1)

def triangle(g):
    return {w: F(2**w.count(0), 4**g) for w in product(Alphabet, repeat=g)}

def sparse(g, rng):
    # Just ONE word above 2**g.
    n=2**g+1
    return {w:F(1,n) for w in rng.sample(list(product(Alphabet,repeat=g)),n)}

def blend(a,b):
    return {w:(a.get(w,0)+b.get(w,0))/2 for w in set(a)|set(b)}

def words(tables):
    for blocks in product(*[q.items() for q in tables]):
        yield tuple(chain.from_iterable(w for w,p in blocks)), prod(p for w,p in blocks)

def integer(s,w):
    y=0
    for i,d in enumerate(w,1):
        y=2*y+(s+i)*d
    return y

def real(s,tables,b):
    # phi(x)=(2-|8x|)_+. The scaling identity holds for this compact test too.
    T=Counter()
    for w,p in words(tables):
        h=len(w)
        y=integer(s,w)
        for v in (y//2**h, y//2**h+1):
            u=(2<<h)-abs((v*2**h-y)<<(b+3))
            if u>0:T[v]+=p*F(u*2**b,2**h)
    return T

def modular(z,tables,h):
    T=Counter()
    for w,p in words(tables):
        y=integer(z-h,w[-h:] if h else ())
        T[-y%(1<<h)]+=p*2**h
    return T

def split():
    rng=Random(177356)
    sizes=Counter()
    for g in (1,2,3):
        P=triangle(g)
        R=sparse(g,rng)
        Q=blend(P,R)
        for order in ((P,Q,R),(R,Q,P),(Q,P,R)):
            T=order[0]
            for s in (10,35,74):
                b=s%3
                W=real(s,order,b+g)
                W1=real(s+g,order[1:],b)
                for v in range(-s-3,s+4):
                    assert W[v]==sum((2**g)*p*W1[(v<<g)-integer(s,w)] for w,p in T.items())
                    sizes['real']+=1
                for k in range(1,2*g+1):
                    old=modular(s,order[:2],k)
                    long=modular(s+g,order,k+g)
                    short=modular(s+g,order,k)
                    step=Counter()
                    for w,p in order[-1].items():
                        for x,u in old.items():
                            step[((x<<g)-integer(s,w))%2**(k+g)]+=u*2**g*p
                    assert step==long
                    assert sum(short.values())==2**k
                    for v in range(1<<k):
                        assert sum(long[v+(i<<k)] for i in range(1<<g))==2**g*short[v]
                        sizes['modular']+=1
                    for starts in (-2,1,8):
                        for w,p in order[-1].items():
                            end=(starts<<g)-integer(s,w)
                            assert end==integer(s,tuple(-x for x in w))+(starts<<g)
                            sizes['edges']+=1
        # Compare the nested orthogonality calculation at every pair of frequencies.
        o=(P,Q)
        h=2*g
        k=h-g
        n=1<<h
        diag=F()
        for z in range(n):
            long=modular(z,o,h)
            short=modular(z,o,k)
            diag+=sum((long[v]-short[v%(1<<k)])**2 for v in range(n))
        mult=Counter()
        terms=list(words(o))
        for w,p in terms:
            for u,q in terms:
                diff=tuple(x-y for x,y in zip(w,u))
                D=sum(x<<i for i,x in enumerate(reversed(diff)))
                W=sum(i*(x<<i) for i,x in enumerate(reversed(diff)))
                for r in range(g):
                    mod=1<<(h-r)
                    if D%mod==0 and (2*W)%mod==0:
                        mult[r]+=p*q*(mod//2)*(1 if W%mod==0 else -1)
                sizes['pairs']+=1
        assert sum(mult.values())==diag/n**2
    print('exact split checks',dict(sizes),flush=True)

def check_pruning():
    rng=Random(177357)
    paths=positive=cert=0
    for test in range(48):
        g=2
        m=5
        n=3
        # Independent arbitrary positive left and right weights on small layered graphs.
        f=[[F(rng.randrange(1,101),100) for _ in range(n)] for _ in range(m+1)]
        w=[[F(rng.randrange(1,101),100) for _ in range(n)] for _ in range(m+1)]
        if test%2==0:
            f=[[F(rng.randrange(99,102),100) for _ in range(n)] for _ in range(m+1)]
            w=[[F(rng.randrange(99,102),100) for _ in range(n)] for _ in range(m+1)]
        T=[[[F(1,n) if test%2==0 else F(rng.randrange(4),5) for b in range(n)]
            for a in range(n)] for i in range(m)]
        mu=[[F(x*y) for x,y in zip(a,b)] for a,b in zip(f,w)]
        P={(i,):(mu[0][i],F(1)) for i in range(n)}
        limit=sum(mu[0])
        for i in range(m):
            E=[[f[i][a]*T[i][a][b]*w[i+1][b] for b in range(n)] for a in range(n)]
            O=[sum(r) for r in E]
            I=[sum(r) for r in zip(*E)]
            limit-=sum(abs(x-y) for x,y in zip(O,mu[i]))
            limit-=sum(abs(x-y) for x,y in zip(I,mu[i+1]))
            R=defaultdict(F)
            B={}
            for path,(amount,weight) in P.items():
                a=path[-1]
                for b in range(n):
                    v=amount*E[a][b]/max(O[a],mu[i][a])
                    if not v:continue
                    R[b]+=v
                    B[path+(b,)]=(v,weight*T[i][a][b])
            P={}
            for path,(v,u) in B.items():
                b=path[-1]
                v*=min(F(1),mu[i+1][b]/R[b])
                assert v<=f[0][path[0]]*w[i+1][b]*u
                P[path]=(v,u)
                paths+=1
            mass=sum(v for v,u in P.values())
            assert mass>=limit
            positive+=mass>0
            cert+=limit>0
    print('rational pruning', paths, 'prefixes, positive',positive,'nonvacuous bounds',cert,flush=True)

def dynamic(M):
    D=Counter({(0,0,0,0):1})
    checks=0
    for m in range(1,M+1):
        P=Counter()
        for (d,w,j,s),cnt in D.items():
            for a in Alphabet:
                x=2*d-m*a
                if abs(x)<=m+2:
                    P[x,w+(a!=0),j+(a*s<0),a or s]+=cnt
        D=P
        C=Counter()
        for (x,w,j,s),cnt in D.items():
            if x==0:C[w,j]+=cnt
        A=Counter()
        for (w,j),cnt in C.items():A[j]+=cnt
        if m<=12:
            brute=Counter()
            true=Counter()
            for v in product(Alphabet,repeat=m):
                if sum((i+1)*x*2**(m-i-1) for i,x in enumerate(v)):continue
                nz=[x for x in v if x]
                j=sum(x!=y for x,y in zip(nz,nz[1:]))
                brute[len(nz),j]+=1
                if not nz:continue
                D0=sum(x<<i for i,x in enumerate(reversed(v)))
                if D0<0:nz.insert(0,1)
                true[sum(x!=y for x,y in zip(nz,nz[1:]))]+=1
            assert C==brute and not true[0]
            for j in range(1,m+1):
                assert true[j]*2==A[j]+A[j-1]-(j==1)
                checks+=1
        if m in (6,12,24,32,48,64,80,96,M):
            print('M',m,'nonempty cells',len(C),'total',sum(C.values()),
                'w max',max(w for w,j in C),'j max',max(A),
                'first A',list(A[j] for j in range(1,6)),flush=True)
    print('paired integer-flip checks',checks,flush=True)

def adjust():
    weights=1
    last=0
    power=0
    for a in range(2,1001):
        m=(1<<a)-2
        assert m-a>=last
        assert integer(m-a,(1,)+(-1,)*(a-1))==0
        last=m
        weights|=weights<<a
        if a>=4:
            top=a*(a+1)//2-1
            assert weights==(1<<(top+1))-1-2-(1<<(top-1))
        power+=1
    # Round arbitrary target pairs by four perturbations and repair joins.
    rng=Random(177358)
    segments=0
    for test in range(100):
        a=b=0
        L=[rng.randrange(8,80)*100 for _ in range(2000)]
        for l in L:
            X=l//20 + rng.randrange(-l//100,l//100)
            Y=l//20 + rng.randrange(-l//100,l//100)
            a+=X if a<0 else -X
            b+=Y if b<0 else -Y
            assert max(abs(a),abs(b))<=max(L[:1]+[8000])*6//100
            segments+=1
        assert (weights>>(5000-a))&1
        j=len(L)//2-b
        old=-1
        joins=0
        for i in range(len(L)):
            first=-old if i<j else old
            joins+=old!=first
            old=rng.choice((first,-first))
        assert joins==j
    print('power loops',power,'controlled segments',segments,flush=True)

if __name__=='__main__':
    adjust()
    check_pruning()
    split()
    dynamic(96)
