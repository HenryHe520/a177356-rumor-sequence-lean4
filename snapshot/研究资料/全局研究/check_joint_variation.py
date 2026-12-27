"""Test cyclic variation and the phase support using exact integers and rationals."""
from fractions import Fraction
from random import Random
from collections import Counter

def runs(f):
    return sum(f[i]>f[i-1] for i in range(len(f)))

def moves(f,indices):
    w=[f[j] for j in indices]
    return sum(b>a for a,b in zip(w,w[1:])),sum(a>b for a,b in zip(w,w[1:]))

def verify(f,t):
    m=len(f)
    H=m-t
    B=1<<H
    S=2*B-1
    g=f
    R=runs(f)
    V=R
    L=Fraction()
    for j in range(m,t,-1):
        L+=Fraction(R,j)
        g=[g[2*r%j] for r in range(j-1)]
        R0=runs(g)
        assert R0<=2*R
        R=R0
        V+=R
    b=Fraction(sum(f)*(m-sum(f)),m*m)
    a=Fraction(sum(g)*(t-sum(g)),t*t)
    assert (B-R)*max(a,b)<=3*B*L
    assert V*((t+1)*b+3*S)>=S*(t+1)*b
    assert 12*V>=min(6*B,sum(g),t-sum(g))
    return V

def phases(q0):
    q=q0
    a=0
    while q%2==0:
        q//=2
        a+=1
    L=max(1,a+q*(q-1))
    for v in range(q0):
        S={0}
        for i in range(L):
            S|={(u-(v-i)*(1<<i))%q0 for u in S}
        assert all((u+(1<<L))%q0 in S for u in S)
    return L

def sample(t,H,rng):
    m=t+H
    f=[rng.randrange(2) for _ in range(m)]
    G=Counter()
    for s in range(m,t-1,-1):
        G["cyc"]+=runs(f)
        if s%16==14:
            u,d=moves(f,range(0,s,8))
            G["D8"]+=u+d
        if s%5==1:
            u,d=moves(f,[r for r in range(2,s,9) if s<5*r<4*s])
            G["rise9"]+=u; G["fall9"]+=d
        if s==t:
            G["P"]=min(sum(f),s-sum(f))
        else:
            f=[f[2*r%s] for r in range(s-1)]
    print("window",t,H,dict(G))

if __name__=="__main__":
    cases=0
    for m in range(2,13):
        for word in range(1<<m):
            f=[(word>>j)&1 for j in range(m)]
            for t in range(1,m+1):
                verify(f,t)
                cases+=1
    print("exhaustive",cases)
    rng=Random(177356)
    for _ in range(600):
        t=rng.randrange(100,1800)
        H=rng.randrange(1,50)
        verify([rng.randrange(2) for i in range(t+H)],t)
    print("random",600)
    print("phase lengths", [phases(q) for q in range(1,24)])
    for k in (10,12,14,16):
        t=1<<k
        H=k//2
        s=t+H
        V=verify([0]*(s//2)+[1]*(s-s//2),t)
        print("one arc",t,H,V,"upper",(2<<H)-1)
        sample(t,k,rng)
