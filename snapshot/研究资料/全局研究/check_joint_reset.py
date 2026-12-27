"""Deterministic full-layer common inputs and exact finite checks.
The proof does not require a numerical mixing constant.
"""
import itertools
from collections import Counter
import numpy as np


def at(x,m,b):
    return (2*x+b)%m


def follow(start,r,word):
    for i,b in enumerate(word,start+1):
        r=at(r,i,b)
    return r


def loss(values):
    c=Counter(values)
    pairs=sum(m*(m-1)//2 for m in c.values())
    D=len(values)-len(c)
    assert pairs<=D*(D+1)//2<=D*D
    return pairs,D


def block(start,roots,h):
    # Exact conditional expectation using all ordered pairs including duplicates.
    assert 1<=h<=30 and 2<=len(roots)<5000
    assert len(roots)==len(set(roots)) and min(roots)>=0 and max(roots)<start
    stop=start+h
    matrices=[np.eye(stop,dtype=np.uint32)]
    for m in range(stop,start,-1):
        prev=matrices[-1]
        x=np.arange(m-1,dtype=np.int64)
        a,b=at(x,m,0),at(x,m,1)
        matrices.append(prev[np.ix_(a,a)]+prev[np.ix_(b,b)])
    word=[]
    states=np.array(roots,dtype=np.int64)
    def score(x):
        return int(matrices[-1][np.ix_(x,x)].sum(dtype=np.uint64))
    old=initial=score(states)
    for m in range(start+1,stop+1):
        matrices.pop()
        A,B=at(states,m,0),at(states,m,1)
        v,w=score(A),score(B)
        assert v+w==old
        bit=int(w>v)
        word.append(bit)
        states=(A,B)[bit]
        old=max(v,w)
    chosen=list(map(int,states))
    assert chosen==[follow(start,x,word) for x in roots]
    p,d=loss(chosen)
    full=(initial-(len(roots)<<h))//2
    assert p*(1<<h)>=full and old==2*p+len(roots)
    return word,sorted(set(chosen)),full,p,d


def finish(s,x):
    # Force state m/2 at m-1, then write zero and take the greedy last term at m.
    for h in range(1,4*s.bit_length()+15):
        m=s+h+1
        if m%2:continue
        can=[{m//2}]
        for i in range(m-1,s,-1):
            can.append({r for r in range(i-1) if any(at(r,i,b) in can[-1] for b in (0,1))})
        if x not in can[-1]:continue
        word=[]
        for i in range(s+1,m):
            can.pop()
            b=next(b for b in (0,1) if at(x,i,b) in can[-1])
            x=at(x,i,b)
            word.append(b)
        assert x==m//2
        return word+[0]
    raise AssertionError("no short finish in this finite sample")


def greedy_whole(t,h):
    s=t+2
    tail=[0,0]
    roots=list(range(s))
    ranks=[s]
    for _ in range(32):
        if len(roots)==1:break
        prior=roots
        word,roots,full,p,d=block(s,roots,h)
        while d==0 and h<30:
            h=min(30,h+4)
            word,roots,full,p,d=block(s,prior,h)
        s+=h
        tail+=word
        ranks.append(len(roots))
    assert len(roots)==1
    tail+=finish(s,roots[0])
    m=t+len(tail)
    assert m%2==0 and any(tail)
    E=int("".join(map(str,tail)),2)
    for start in range(t+2):
        x=start
        total=0
        for i,e in enumerate(tail,t+1):
            b=int(2*x+e>=i)
            x=2*x+e-i*b
            total=2*total+i*b
        assert b==1 and x==0 and (start<<len(tail))+E==total
    if t<=14:
        # Verify by subtracting the true weights on the translated dyadic grid.
        for j in range(1<<(t+1)):
            rem=(j<<len(tail))+E
            for i in range(1,m+1):
                a=i<<(m-i)
                if rem>=a:
                    rem-=a
                    last=i
            assert rem==0 and last==m
    print('t',t,'m',m,'ranks',ranks,'length',len(tail),'translation',E,'/ 2^',m,flush=True)


def audit():
    n_sets=n_words=n_state=0
    for t in range(2,10):
        for mask in range(1<<t):
            roots=[i for i in range(t) if (mask>>i)&1]
            if len(roots)<2:continue
            h=3+(mask%6)
            opt,img,full,p,d=block(t,roots,h)
            pts=0
            for w in itertools.product((0,1),repeat=h):
                vals=[follow(t,x,w) for x in roots]
                z,D=loss(vals)
                pts+=z
                # Integer version of (1-D/r)^(-a) >= 1 + a^2 D^2/(2r^2)
                k=len(roots)
                for a in (1,3,7):
                    assert 2*k*k*k**a>=(2*k*k+a*a*D*D)*(k-D)**a
                    n_state+=1
                n_words+=1
            assert pts==full
            n_sets+=1
    print('sets',n_sets,'all words',n_words,'power inequalities',n_state,flush=True)


if __name__=='__main__':
    audit()
    for t in [4,9,14,24,48,96,192,384,512]:
        greedy_whole(t,2*t.bit_length()+3)
    print("OK")
