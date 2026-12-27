"""Joint law for first meetings beyond log(t). Small exact and phase checks."""
from collections import defaultdict,Counter
from math import pi,cos,prod,ceil,log2
from cmath import exp
from random import Random
from check_switches import words

R=Random(284)
stats=Counter()

def e(x):
    return exp(2j*pi*x)

def trace(t,r,h):
    X=0
    for i in range(t+1,t+h+1):
        b,r=divmod(2*r,i)
        X=2*X+b
    return X,r

def back(s,y,x,h):
    bad=0
    z=y
    for i in range(h):
        j=s-i
        z+=j*(x>>i&1)
        assert z%2==0
        z//=2
        assert 0<=z<=j
        if not bad and z>=j-1:
            bad=j-1
            assert trace(bad,z,s-bad)[1]==y
    return z,bad

def maxerr(c,weight,s):
    # Max absolute error on integer intervals within [0,s].
    lo=hi=0
    base=0
    for j,v in sorted(c.items()):
        lo=min(lo,base-j*weight)
        base+=v
        hi=max(hi,base-(j+1)*weight)
    lo=min(lo,base-s*weight)
    return hi-lo

def check_layer(t,h,k,C,w):
    s=t+h
    m=1<<h
    q=1<<k
    Q=q*m
    forward=defaultdict(list)
    for r in range(t):
        x,y=trace(t,r,h)
        forward[y].append((x,r))
    actual=Counter()
    observed=defaultdict(Counter)
    def signs(x,y):
        return x&~y,y&~x,x&C
    for y,group in forward.items():
        for x,r in group:
            for v,r2 in group:
                if (x^v)&1:
                    actual[x,v,r,r2,y]+=1
                    observed[signs(x,v),r%q][y]+=1
    stats['pairs']+=sum(actual.values())
    reverse=Counter()
    classes=defaultdict(list)
    f=[s*i-w[i] for i in range(m)]
    for x in range(m):
        classes[f[x]%m].append(x)
    formal=defaultdict(list)
    invalid=set()
    for a,group in classes.items():
        for x in group:
            for v in group:
                if not ((x^v)&1):continue
                L=signs(x,v)
                formal[L].append(x)
                for y in range(-a%m,s,m):
                    r,j=back(s,y,x,h)
                    r2,j2=back(s,y,v,h)
                    assert r-r2==(f[x]-f[v])//m
                    if j or j2:
                        stats['invalid']+=1
                        invalid.add(y)
                    else:
                        reverse[x,v,r,r2,y]+=1
    assert actual==reverse and len(invalid)<=2*h
    stats['layers']+=1
    err=0
    for L,X in formal.items():
        A,B,U=L
        E=[i for i in range(h) if not ((A|B|C)>>i&1)]
        assert len(X)==(1<<len(E))
        for b in range(q):
            err+=maxerr(
                 {y:Q*u for y,u in observed[L,b].items()},len(X),s)
        if R.randrange(11)==0:
            j=R.randrange(1,Q)
            coef=sum(e(j*(-f[x]%Q)/Q) for x in X)/len(X)
            pred=prod(abs(cos(pi*((j*(s-i)*(1<<i))%Q)/Q)) for i in E)
            assert abs(abs(coef)-pred)<1e-10
            stats['phases']+=1
    return err/(Q*t),sum(len(X) for X in formal.values())/m

def check_windows(l,H,C):
    m=1<<l
    a=(H+1)//2
    w=words(l)
    samples=[]
    for x in range(1,m,2):
        for y in range(0,m,2):
            s=(w[x]-w[y])*pow(x-y,-1,m)%m
            samples.append((s,~(x^y|C)))
    M=[]
    for b in range(0,l+1):
        p=1<<b
        M.append(max(max(Counter((x*s-w[x])%p for x in range(p)).values())
                     for s in range(p)))
    for d in range(H):
        j=(1+2*R.randrange(1<<(H-1-d)))<<d
        U=[i for i in range(a,l) if H-i-d>0 and not C>>i&1]
        V=[i for i in range(1,a) if a<H-i-d<=l and not C>>i&1]
        assert set(U).isdisjoint(V)
        assert len(U)+len(V)>=2*(l-a-max(0,d-(H-l)))-C.bit_count()-1
        sqp=sqq=tot=0
        def factor(s,i):
            Q=1<<(H-i)
            return abs(cos(pi*((j*(s-i))%Q)/Q))
        for s,E in samples:
            P=prod(factor(s,i) for i in U if E>>i&1)
            Q=prod(factor(s,i) for i in V if E>>i&1)
            sqp+=P*P
            sqq+=Q*Q
            tot+=P*Q
        assert sqp/len(samples)<=2*M[a]*.75**len(U)+1e-10
        assert sqq/len(samples)<=M[l-a]*.75**len(V)+1e-10
        assert tot**2<=sqp*sqq+1e-4
        stats['window tests']+=1
        stats['window entries']+=len(samples)

def main():
    for l in range(2,10):
        for H in {l,l+1,l+l//2}:
            for C in {0,R.randrange(1<<l)}:
                check_windows(l,H,C)
    for n in range(3,10):
        N=1<<n
        for h,k,C in [(n-1,0,0),(n,0,0),(n+1,0,0),(n+1,1,3),(n+2,2,9)]:
            w=words(h)
            err=mass=0
            for t in range(N,2*N):
                u,v=check_layer(t,h,k,C,w)
                err+=u
                mass+=v
            print('n h k C',n,h,k,C,'mean signed error',round(err/N,8),
                  'formal mass',round(mass/N,8),flush=True)
    print(dict(stats),'ok')

if __name__=='__main__':main()
