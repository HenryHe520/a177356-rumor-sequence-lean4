"""Finite cross-checks for the two endpoint tests and the centered coefficient."""
from collections import Counter
from itertools import product

def words(t,h):
    # Explicit expansion of all factors, with multiplicity.
    w=[0]
    for m in range(t+1,t+h+1):
        w=[2*x+b for x in w for b in (0,m)]
    return w

def move(W,n):
    # Number of positive formal words at each endpoint (ignore zero descendants).
    R=Counter()
    for r,k in W.items():
        for v in (2*r,2*r-n):
            if 1<=v<=n+1:R[v]+=k
    return R

def fold(W,n):
    D=Counter()
    for r,k in W.items():D[min(r,n+2-r)]+=k
    return D

def tent_step(A,n):
    B=Counter()
    for r,k in A.items():
        x=min(2*r,n+2-2*r)
        B[x]+=k*(1+(x==1))
    return B

def formal():
    checks=0
    for t in range(4,49):
        W=Counter(range(1,t+2))
        A=fold(W,t)
        for h in range(14):
            n=t+h
            R=Counter(words(t,h))
            mod=1<<h
            P=Counter()
            for v,k in R.items():P[-v%mod]+=k
            assert all(W[r]==P[r%mod] for r in range(1,n+2))
            assert A==fold(W,n)
            assert A[2]==2*W[2]
            if t%2==0:
                s=t+1
                y=t//2+1
                z=y
                for m in range(s,n+1):z=2*z%m
                if z and h:
                    u=1
                    count=0
                    for m in range(s+1,n+1):
                        u=2*u%m
                        count+=u==1
                    assert R[mod*y-2]==(2**count if u==2 else 0)
            if n%2==1:
                nxt=move(W,n+1)
                assert nxt[2]==W[1]+W[(n+1)//2]
            W=move(W,n+1)
            A=tent_step(A,n+1)
            checks+=1
    print('full subset-sum histograms',checks)

def real(s,end,detail=False):
    assert s%2
    W=Counter({(s+1)//2:1})
    z=(s+1)//2
    last=-1
    count=0
    nonzero=[]
    runs=[]
    for m in range(s,end+1):
        p=z
        z=2*z%m
        if not z: break
        W=move(W,m)
        if z==1:
            if last>=0:runs.append(count)
            last+=1
            count=0
        if z==2:
            if p!=1:count+=1
            assert W[2]==2**last
            nonzero.append((m,W[2]))
        else: assert not W[2]
    if detail:print('real',s,'complete digits',runs,'nonzero',nonzero,'death',m if z==0 else None)
    return m-s

def cohort(t,end):
    A=Counter()
    for x in range(1,t+2):A[min(x,t+2-x)]+=1
    merges=0
    dual=[]
    hits=Counter()
    single=None
    at2t=None
    for S in range(t,end):
        if S==2*t:at2t=len(A)
        if S%2:
            u=1 in A
            v=(S+1)//2 in A
            if u or v:hits[u,v]+=1
            if u and v:dual.append(S+1)
        # In-place loop over distinct folded states. Count multiplicities at small t.
        if t<=256:
            B=tent_step(A,S+1)
            if S%2:assert B[2]==A[1]+A[(S+1)//2]
        else:B={min(2*d,S+3-2*d) for d in A}
        assert len(B)<=len(A)
        if S%2 and u and v:assert len(B)<len(A)
        merges+=len(A)-len(B)
        if len(B)==1 and single is None:single=S+1
        A=B
    assert len(dual)<=merges<=(t+2)//2-1
    print('pool',t,'to',end,'at 2t',at2t,'final',len(A),'single',single,
          'U only',hits[1,0],'V only',hits[0,1],'both',dual)
    return dual

def long_examples():
    for h in list(range(1,65))+[256,1024,4096]:
        for a in (4,5,7,18):
            M=(2*a)<<h
            t=M-h-1
            u,v=2*a,t+2-a
            for j in range(1,h+1):
                assert min(u,v)>2
                u=2*u%(t+j)
                v=2*v%(t+j)
            assert u==1 and 2*v==M+2
            assert 2*u%M==2*v%M==2
    print('explicit ambiguous lengths through 64 plus 256,1024,4096, four multipliers each')

if __name__=='__main__':
    formal()
    long_examples()
    print('real layer comparisons',sum(real(s,4096) for s in range(17,514,2)))
    for s in [75,127,207,17243,54223,250907]:real(s,1048576,True)
    for t in [4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]:
        cohort(t,max(65536,8*t))
    print('PASS congruences, mass, live coefficients, and collision budgets')
