"""Finite checks for the one-row event, including all branch choices."""
from collections import Counter
from random import Random

def step(x,i,e,extra=True):
    a=2*x+e
    if a<i:
        return (a,)
    if extra and a<=i+1:
        return (a-i,a)
    return (a-i,)

def multiply(t,e):
    paths={(v,v):1 for v in range(t+2)}
    labels={v:0 for v in range(t+2)}
    sizes=[len(labels)]
    for i,b in enumerate(e,t+1):
        nxt=Counter()
        new={}
        for (v,x),w in paths.items():
            for j,z in enumerate(step(x,i,b)):
                nxt[v,z]+=w
                new[z]=labels[x] if j==0 else i
        labels=new
        sizes.append(len(labels))
        for h,l in enumerate(sorted(y for y in labels.values() if y>0),1):
            assert h<=sizes[l-t]
        assert len(set(y for y in labels.values() if y))==sum(y>0 for y in labels.values())
        paths=nxt
    return paths

def direct(t,e):
    a,m=0,t+len(e)
    for b in e: a=2*a+b
    F=[0]
    for i in range(t+1,m+1): F=[2*x+i*b for x in F for b in (0,1)]
    result=Counter()
    for y in F:
        for v in range(t+2):
            z=(v<<len(e))+a-y
            if 0<=z<=m+1:
                result[v,z]+=1
    return result

def support(t,e):
    S=set(range(t+2))
    for i,b in enumerate(e,t+1):
        S={z for x in S for z in step(x,i,b)}
    return S

def exact():
    checked=rows=continued=0
    for t in range(1,8):
        for L in range(1,9):
            for v in range(1<<L):
                e=[(v>>j)&1 for j in range(L)]
                P=multiply(t,e)
                assert P==direct(t,e)
                checked+=1
                S={y for x,y in P}
                assert S==support(t,e)
                if len(S)==1:
                    rows+=1
                    y=next(iter(S))
                    for more in ([0,1,1,0,1],[1,0,0,0,0]):
                        C=multiply(t,e+more)
                        Z=multiply(t+L,more)
                        assert C==Counter({(x,z):P[x,y]*Z[y,z] for x in range(t+2)
                             for u,z in Z if u==y})
                        continued+=1
    print('all path and charge checks',checked,'single rows',rows,'rank-one products',continued)

def one_row(t,M):
    S={tuple(range(t+2)):1}
    for i in range(t+1,M+1):
        nxt=Counter()
        for a,c in S.items():
            for e in (0,1):
                nxt[tuple(sorted({z for x in a for z in step(x,i,e)}))]+=c
        S=nxt
        if i in (2*t,3*t,4*t):
            n=sum(S.values())
            assert n==1<<(i-t)
            y=sum(c for a,c in S.items() if len(a)==1)
            avg=sum(len(a)*c for a,c in S.items())
            print('t,m,sets,one-row words,total,probability,mean',t,i,len(S),y,n,round(y/n,7),round(avg/n,7))

def sample():
    r=Random(177356141)
    count=3000
    for t in (32,128,512):
        sizes=Counter()
        for _ in range(count):
            S=set(range(t+2))
            for i in range(t+1,4*t+1):
                e=r.getrandbits(1)
                S={z for x in S for z in step(x,i,e)}
            sizes[len(S)]+=1
        print('t, trials, at 4t: survivors histogram',t,count,sorted(sizes.items()))

if __name__=='__main__':
    exact()
    for t in [3,5,8,12,16]:one_row(t,4*t)
    sample()
