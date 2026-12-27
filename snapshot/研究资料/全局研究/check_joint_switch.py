"""Exact finite checks for multivariate transfer, carry switches and ranks."""
from collections import Counter
from itertools import product, combinations
from random import Random
rng=Random(177356137)

def wt(v):
    return sum(i<<i for i in range(v.bit_length()) if (v>>i)&1)

def span(v):
    return max(v)-min(v)

def triangular():
    count=0
    for r in range(2,6):
        for _ in range(1500):
            n=rng.randrange(1,10000)
            x=[0]+[rng.randint(-n-1,n+1) for _ in range(r-1)]
            rhs=sum(max(0,n-span([2*a-n*b for a,b in zip(x,word)]))
                    for word in product((0,1),repeat=r))
            assert rhs==2*max(0,n-span(x))
            count+=1
    print('triangle identities',count)

def carry():
    total=0
    for d in (1,2,3,5,8):
        b=8
        L=b+1+d.bit_length()
        valid=0
        while valid<1200:
            g=rng.randint(1,15); M=1<<L
            D=[0]+[rng.randint(-M<<g,M<<g) for _ in range(d)]
            if any(min((a-bb)%(1<<(g+b)),(bb-a)%(1<<(g+b))) < 2<<g
                   for a,bb in combinations(D,2)):
                continue
            xi=[rng.randint(-255,255) for _ in range(d)]
            xi.insert(0,-sum(xi))
            if not any(xi):
                continue
            t=max(range(d+1),key=lambda i: abs(xi[i]))
            low=rng.randrange(1<<g)
            offsets=[(low+a)>>g for a in D]
            u=(M//2-1-offsets[t])%M
            y=[(u+a)%M for a in offsets]
            assert u<M-1 and max(y)<M-1
            assert all((u+a)//M==(u+1+a)//M for a in offsets)
            runs=[((a+1)&-(a+1)).bit_length()-1 for a in y]
            assert runs[t]==L-1 and max(runs[:t]+runs[t+1:])<b
            A=sum(c*(2<<l) for c,l in zip(xi,runs))
            dw=sum(c*(wt((a+1)<<g)-wt(a<<g)) for a,c in zip(y,xi))
            assert A!=0 and dw==A<<g
            valid+=1; total+=1
    print('simultaneous carries',total)

def middle():
    cnt=0
    for d in range(1,8):
        for _ in range(500):
            h=rng.randint(2,50); n=rng.randint(h,h+100)
            j=rng.randrange(1,d+1)
            X=[rng.randrange(1<<(h-2)) for _ in range(d+1)]
            def F(b):return n*b-wt(b)
            A=[F(b+((i==j)<<(h-2))) for i,b in enumerate(X)]
            B=[F(b+((1+(i==j))<<(h-2))) for i,b in enumerate(X)]
            for k in range(1,d+1):
                assert A[0]-A[k]-B[0]+B[k]==-((k==j)<<(h-1))
                cnt+=1
    print('isolated coordinate shifts',cnt)

def moments():
    count=0
    for d in (1,2,3):
        for l in range(1,5):
            Q=1<<l; n=8+l
            F=[n*b-wt(b) for b in range(Q)]
            A=Counter(f+v for f in F for v in range(n+2))
            for _ in range(7):
                x=rng.sample(range(9),d+1)
                for gap in (False, True):
                    left=0
                    for word in product(F,repeat=d+1):
                        y=[Q*a-b for a,b in zip(x,word)]
                        if gap and abs(y[0]-y[1])>n//2: continue
                        left+=span(y)<=n+1
                    C=Counter()
                    for a,b in product(F,repeat=2):
                        dist=Q*(x[1]-x[0])+a-b
                        if abs(dist)>(n//2 if gap else n+1):continue
                        for r in range(n+2):
                            C[a+r]+=1
                    right=0
                    for J,ct in C.items():
                        for z in x[2:]:
                            ct*=sum(A[J+Q*(z-x[0])+i*(n+2)] for i in (-1,0,1))
                        right+=ct
                    assert left*(n+2)<=right
                    count+=1
    print('holder input counts',count)

def check_paths():
    cases=0
    for t in range(3,11):
        states=list(range(t))
        for h in range(1,8):
            F=[(t+h)*b-wt(b) for b in range(1<<h)]
            for E in range(1<<h):
                x=states[:]
                for l in range(1,h+1):
                    x=[(2*v+((E>>(h-l))&1))%(t+l) for v in x]
                D=Counter(x)
                old={v:[v] for v in range(t+h)}
                for j in range(h,0,-1):
                    i=t+j
                    e=(E>>(h-j))&1
                    old={z:[(v+i*b)//2 for v in vs for b in (0,1)
                            if (v+i*b)%2==e and (v+i*b)//2<i-1]
                         for z,vs in old.items()}
                assert all(sorted(vs)==[a for a,y in enumerate(x) if y==z] for z,vs in old.items())
                assert all(len(vs)==D[z] for z,vs in old.items())
                for z,vs in old.items():
                    assert all((v<<h)+E-z in F for v in vs)
                for k in (3,4):
                    if k>t: continue
                    merges=0
                    for y in combinations(x,k):
                        if (k==3 and len(set(y))==1) or (k==4 and y[0]==y[1] and y[2]==y[3]):
                            merges+=1
                    assert merges<=(t+h)**(k-2)*max(D.values())**k
                cases+=1
    print('reverse maps and early double collision tests',cases)

if __name__=='__main__':
    triangular()
    carry()
    middle()
    moments()
    check_paths()
