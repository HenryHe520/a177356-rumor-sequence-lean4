"""Exact checks for fresh dyadic truncations and their additional greedy length."""
from functools import lru_cache
from collections import Counter
from math import log,log2,exp
from random import Random


def finish(s,y,b):
    # x=y at s-1, input 1 and then zeroes
    y=2*y+1
    if y>=s:y-=s
    if not y:return 0
    for j in range(1,b+1):
        y*=2
        if y>=s+j:y-=s+j
        if not y:return j
    return None


def W(x):
    return sum(i<<i for i in range(x.bit_length()) if (x>>i)&1)


@lru_cache(None)
def candidates(j):
    # Key of a word is the implied residue class of the initial layer s.
    Q=2<<j
    tab=[[] for i in range(Q)]
    for x in range(1,Q,2):
        w=W(x)
        t=((w+Q//2)*pow(x,-1,Q)-j)%Q
        tab[t].append((x,w))
    assert sum(map(len,tab))*2==Q
    return tab


def cells(s,b):
    valid={}
    cnt=0
    for j in range(b+1):
        Q=2<<j
        for x,w in candidates(j)[s%Q]:
            cnt+=1
            k,r=divmod((s+j)*x-w-Q//2,Q)
            assert r==0
            if not 0<=k<=s:continue
            y=k
            for i in range(s,s+j+1):
                y=2*y+(i==s)
                d=int(y>=i)
                if d!=(x>>(s+j-i))&1:
                    break
                y-=d*i
            else:
                assert y==0 and k not in valid and finish(s,k,b)==j
                valid[k]=j
    return valid,cnt


def check_small():
    n=m=0
    for s in range(3,401):
        b=min(14,2*s.bit_length())
        v,c=cells(s,b)
        for k in range(s+1):
            assert v.get(k)==finish(s,k,b)
            n+=1
        m+=c-len(v)
    print('upper states included, comparisons',n,'inadmissible words',m,flush=True)


def direct(K,J):
    c=Counter()
    free=0
    for a in range(1<<(K+1)):
        good=True
        for s in range(6,K+1):
            z=a>>(K-s)
            if z%2==0:continue
            z<<=J
            for i in range(1,s+J+1):
                x=i<<(s+J-i)
                if z>=x:z-=x
                if not z:
                    assert i>=s
                    good=False
                    c[s,i-s]+=1
                    break
        free+=good
    return c,free


def exact(T,M,b,check=False):
    # Track all prefixes, and separately the prefixes still avoiding every event.
    P=[1,1]
    A=[1,1]
    total=0
    err=0
    mean=0
    expected=0
    counts=Counter()
    for s in range(1,M+1):
        v={}
        if s>=T:
            v,c=cells(s,b)
            err+=c-len(v)
            total+=c/(2*s)
            mean+=sum(P[y] for y in v)/(1<<(s+1))
            expected+=(b+1)/(4*s)
            if check:
                for y,j in v.items():
                    counts[s,j]+=P[y]<<(M-s)
        Q=[0]*(s+2)
        B=[0]*(s+2)
        for y in range(s+1):
            for e in (0,1):
                z=2*y+e
                if z>=s:z-=s
                Q[z]+=P[y]
                if not e or y not in v:
                    B[z]+=A[y]
        P,A=Q,B
        assert sum(P)==1<<(s+1)
    if check:
        c,f=direct(M,b)
        assert all(counts[key]==c[key] for key in c.keys()|counts.keys()) and f==sum(A)
    void=sum(A)/(1<<(M+1))
    vals=tuple(round(x,9) for x in (mean,total,expected,void,exp(-total)))
    print(T,M,b,'excluded',err,'E[first,formal,smooth] P[void,model]',*vals,flush=True)


if __name__=='__main__':
    check_small()
    exact(6,13,6,True)
    for n in (6,7,8,9,10):
        exact(1<<n,(2<<n)-1,int(1.16*n))
    print('OK')
