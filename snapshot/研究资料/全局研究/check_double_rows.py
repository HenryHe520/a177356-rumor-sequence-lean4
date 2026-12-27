"""One-row matrices related by a factor of two, and odd exact counts."""
from collections import Counter
from check_single_row import step, multiply, direct

def pairs(t,m):
    key = tuple((i,i,1) for i in range(t+2))
    S = {key:(1,0)}
    for i in range(t+1,m+1):
        nxt = {}
        for a,(c,w) in S.items():
            for e in (0,1):
                T=Counter()
                for v,x,l in a:
                    for z in step(x,i,e):
                        T[v,z]+=l
                k=tuple(sorted((v,z,l) for (v,z),l in T.items()))
                n,_=nxt.get(k,(0,0))
                nxt[k]=(n+c,2*w+e)
        S=nxt
    assert sum(c for c,w in S.values())==1<<(m-t)
    # Use disjoint pairs with odd smallest exponent in the doubled row.
    total=0
    cases=0
    for a,(c,w) in S.items():
        if len(set(z for v,z,l in a)) != 1: continue
        if not any(l%2 for v,z,l in a): continue
        dbl=tuple((v,z,2*l) for v,z,l in a)
        if dbl not in S: continue
        h,u=S[dbl]
        total+=min(c,h)
        def bits(x):return [int(z) for z in format(x,'0%db'%(m-t))]
        if cases<4:
            P,Q=multiply(t,bits(w)),multiply(t,bits(u))
            assert Q==Counter({k:v*2 for k,v in P.items()})
            if m-t<=14:assert P==direct(t,bits(w)) and Q==direct(t,bits(u))
            print('example',t,m,format(w,'0%db'%(m-t)),format(u,'0%db'%(m-t)),a)
            for f in ([1,0,0],[0,1,1,0],[1,1,0,0,1,0]):
                U,V=multiply(t,bits(w)+f),multiply(t,bits(u)+f)
                assert V==Counter({k:v*2 for k,v in U.items()})
        cases+=1
    assert total
    print('t,m,matrices,row types,disjoint pairs,input words',t,m,len(S),cases,total,1<<(m-t))

def odd_grid(limit):
    S={1:1,2:1}
    exact=Counter({0:1})
    for i in range(1,limit+1):
        nxt=Counter()
        a=[sum(1<<j for j in step(k,i,0)) for k in range(i+1)]
        b=[sum(1<<j for j in step(k,i,1)) for k in range(i+1)]
        for w,c in S.items():
            x=y=0
            while w:
                bit=w&-w
                k=bit.bit_length()-1
                x^=a[k]
                y^=b[k]
                w^=bit
            nxt[x]+=c
            nxt[y]+=c
        S=nxt
        assert sum(S.values())==1<<(i+1)
        mass=sum(w.bit_count()*c for w,c in S.items())
        num,r=divmod(mass,i+2)
        assert r==0
        if i<=18:
            more=Counter()
            for j,c in exact.items():
                more[2*j]+=c
                more[2*j+i]+=c
            exact=more
            assert num==sum(c%2 for c in exact.values())
        if i in (4,8,12,16,18,20,24,28,32,40,48,56,64) or i==limit:
            print("m,parity sets,odd exact classes,scaled odd count",i,len(S),num,round(mass/2**(i+1),7))
        if len(S)>300000:break

if __name__=='__main__':
    pairs(2,16)
    pairs(4,19)
    odd_grid(64)
