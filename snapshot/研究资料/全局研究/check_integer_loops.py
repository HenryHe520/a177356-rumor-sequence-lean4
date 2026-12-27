"""Check exact loop identities via three independently constructed finite sets."""
from itertools import product
from math import log2
from collections import Counter
import sys

# Low to high digit order. J is unchanged by reversing this order.
def direct(L):
    result={}
    zero=0
    for w in product((-1,0,1),repeat=L):
        if sum((L-i)*(a<<i) for i,a in enumerate(w)):
            continue
        D=sum(a<<i for i,a in enumerate(w))
        if not D:
            assert all(not a for a in w)
            zero+=1
            continue
        sign=[a for a in reversed(w) if a]
        if D<0:sign=[1]+sign
        J=sum(a!=b for a,b in zip(sign,sign[1:]))
        r=D%(1<<L)
        assert r and r not in result
        result[r]=J
    assert zero==1
    return result

# No modular word formula: visit every strictly legal predecessor.
def backward(L,k):
    M=1<<k
    t=M-k+L
    assert 64*(k+L+4)*(1<<L)<M
    pending=[(t+k,0,0,0)]
    result={}
    nodes=0
    while pending:
        i,x,J,stop=pending.pop()
        nodes+=1
        if i==t:
            if 0<x<(1<<L):
                assert stop-t==k-((x&-x).bit_length()-1)
                assert x not in result
                result[x]=J
            continue
        for a in (-1,0,1):
            v=x+i*a
            if v%2: continue
            y=v//2
            if abs(y)>=i-1:continue
            assert y or not x
            pending.append((i-1,y,J+int(x*y<0),stop or (i if y else 0)))
    for r in range(1,1<<L):
        y=r
        for i in range(t+1,t+k+1):
            y=(2*y)%i
            assert y>0
    return result,nodes

def moments(H,small):
    # Values are count, total nonzero count, total switches, last +, last -.
    P={0:(1,0,0,0,0)}
    for l in range(1,H+1):
        Q={}
        for x,(m,w,j,A,B) in P.items():
            for a in (-1,0,1):
                y=2*x-l*a
                if abs(y)>l+1:continue
                n,v,k,C,D=Q.get(y,(0,)*5)
                if a==0:Q[y]=(n+m,v+w,k+j,C+A,D+B)
                elif a==1:Q[y]=(n+m,v+w+m,k+j+B,C+m,D)
                else:Q[y]=(n+m,v+w+m,k+j+A,C,D+m)
        P=Q
        m,w,j,A,B=P[0]
        assert A==B and A+B==m-1
        if l in small:
            R=small[l]
            assert m==len(R)+1
            assert j+(m-1)//2==sum(R.values())
        if l<=16 or l in (24,32,64,128,256,512,1024,H):
            print('L',l,'count' if l<=128 else 'bits',
                  m if l<=128 else m.bit_length(),
                  'log2(C)/L',round(log2(m)/l,9),
                  'mean w/L',round(w/(l*m),9),'mean J/L',round(j/(l*m),9),
                  flush=True)

def modular():
    # For every layer in a short full period compare partial averaging
    # over the target high bits with the independent group removed.
    cases=0
    for g,h,skip in [(1,6,()),(2,6,()),(3,6,((0,0,0),(-1,-1,-1)))]:
        table=set(product((-1,0,1),repeat=g))-set(skip)
        assert len(table)**2>2**(3*g)
        e=sum(b[0]!=0 for b in table)
        count=0
        M=1<<h
        for s in range(M):
            P=Counter()
            Q=Counter()
            for a in product(table,repeat=h//g):
                w=sum(a,())
                y=sum((s-i)*(u<<i) for i,u in enumerate(w))
                P[y%(M>>g)]+=1
                if y%M==0 and w[0]!=0:count+=1
            for a in product(table,repeat=h//g-1):
                w=sum(a,())
                y=sum((s-i)*(u<<i) for i,u in enumerate(w))
                Q[y%(M>>g)]+=len(table)
            assert P==Q
            cases+=1
        assert count==e*len(table)**(h//g-1)
    print('group and terminal checks',cases,flush=True)

if __name__=='__main__':
    H=int(sys.argv[1]) if len(sys.argv)>1 else 1024
    modular()
    small={}
    tot=0
    for L in range(1,13):
        rows=direct(L)
        for k in (L+12,L+14):
            result,nodes=backward(L,k)
            assert rows==result
            tot+=nodes
        assert all(j and abs(j-rows[(1<<L)-r])==1 for r,j in rows.items())
        assert len(rows)==2*sum(j%2 for j in rows.values())
        small[L]=rows
    print('24 strict comparisons, reverse nodes',tot,'nonzero r at L=12',len(small[12]),
          'histogram',sorted(Counter(small[12].values()).items()),flush=True)
    moments(H,small)
