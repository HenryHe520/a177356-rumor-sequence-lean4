"""Two-block slope obstruction. Exact sets of carries and checks of all small residue pairs."""
from collections import defaultdict,Counter,deque
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
from route import here


def automaton(p,q):
    # p,q positive. A minus sign amounts to a fixed translate of the digit set.
    digits=(0,p,q,p+q)
    initial=frozenset([(0,0)])
    queue=deque([initial])
    seen={initial}
    largest=0
    while queue:
        state=queue.popleft()
        largest=max(largest,len(state))
        for b in range(4):
            nxt=set()
            for x,y in state:
                for k in digits:
                    X=x+k-b
                    if (X-2*y)%4==0:nxt.add((X//2,(2*y-X)//4))
            if nxt and (S:=frozenset(nxt)) not in seen:
                seen.add(S)
                queue.append(S)
    assert largest<=(p+q)*((p+q+1)//2)
    return len(seen),largest


def W(x):
    return sum(i*(x&(1<<i)) for i in range(x.bit_length()))


def pair(v):
    return v,W(v)//2


def brute(p,q,n):
    N=1<<n
    assert n%2==0
    raw=defaultdict(set)
    for x,y in product(range(N),repeat=2):
        a,b=pair(x)
        c,d=pair(y)
        i,j=p*a+q*c,p*b+q*d
        raw[i%N,j%N].add((i,j))
    return max(map(len,raw.values()))


def blocks():
    rnd=Random(281)
    checks=targets=0
    for D in (2,4,6):
        N=1<<(2*D)
        for _ in range(2600):
            q=rnd.randrange(1,100,2)
            p=rnd.randrange(-100,101)
            u=rnd.randrange(1<<D,1<<(D+1))|1
            delta=u<<(D+1)
            L=(2*u,-D*u)
            assert (L[0]-2*L[1])%4==2
            assert (1<<D)*L[0]==delta and ((1<<D)*L[1]+(D<<(D-1))*L[0])==0
            x,y=rnd.randrange(N),rnd.randrange(N)
            # T=qU-pV = C + B^D L V. Compute C from the sampled solution.
            c=q*x-(p+delta)*y
            z=q*(W(x)//2)-(p+delta)*(W(y)//2)
            m=(1<<D)-1
            A=q*(x&m)-p*(y&m)
            B=q*(W(x&m)//2)-p*(W(y&m)//2)
            for i in range(D):
                j=i+D
                mask=(1<<i)-1
                dx=c+delta*(y&mask)-A
                dy=z+delta*(W(y&mask)//2)-B
                assert dx%(1<<j)==0
                aa=dx>>j
                assert (dy-(j<<(j-1))*aa)%(1<<j)==0
                bb=(dy-(j<<(j-1))*aa)>>j
                val=(aa-2*bb)%4
                a,b,w=(x>>j)&1,(y>>j)&1,(y>>i)&1
                sol=[(a1,b1,c1) for a1,b1,c1 in product(range(2),repeat=3)
                     if (q*a1-p*b1-2*c1-val)%4==0]
                assert len(sol)==2 and (a,b,w) in sol
                A+=(q*a-p*b)<<j;B+=(q*a-p*b)*j<<(j-1)
                checks+=1
        if D<=4:
            for p,q,u in [(1,3,1),(-3,1,5),(3,1,3),(-4,1,1),(4,3,1)]:
                R=((p+(u<<(D+1)))*pow(q,-1,N))%N
                wt=[W(i)//2 for i in range(N)]
                counts=Counter(((x-R*y)%N,(wt[x]-R*wt[y])%N)
                               for x in range(N) for y in range(N))
                K=automaton(abs(p),q)[1]
                assert max(counts.values())<=K*(1<<D)
                targets+=len(counts)
    print("binary triple identities",checks,"nonempty paired residues",targets,flush=True)

def screen():
    rows=[]
    for line in (here/"ratio_candidates8192.tsv").read_text(encoding="utf-8-sig").splitlines()[1:]:
        a,b=map(int,line.split())
        assert 1<=a<b and gcd(a,b)==1
        rows.append((a,b))
    assert len(set(rows))==len(rows)==274
    excluded=[]
    for a,b in rows:
        first,second=(a,b) if a%2 else (b,a)
        hits=[]
        for p,q,K in [(3,1,5),(1,3,5),(4,1,6),(4,3,16),(1,5,7),(5,1,7),(7,1,15),(1,7,15)]:
            for P in (p,-p):
                value=second*q-first*P
                if not value:continue
                d=(value&-value).bit_length()-1
                if d>=3 and d%2 and 1<<(d-1)>=K**5:
                    hits.append((P,q,d,K))
        if hits:
            P,q,d,K=hits[0]
            excluded.append((a,b,first,second,P,q,d,K))
    print("distinct rejected",len(excluded),"from",len(rows),"by reference",
          sorted(Counter((r[4],r[5],r[6]) for r in excluded).items()),flush=True)
    assert len(excluded)==24
    with (here/"ratio_excluded_odd.tsv").open("w",encoding="ascii",newline="\n") as out:
        print("small\tlarge\ta\tb\tp\tq\td\tK",file=out)
        for r in excluded:print(*r,sep="\t",file=out)


if __name__=="__main__":
    for p,q,s,k in [(1,1,1,1),(1,2,1,1),(1,3,49,5),(1,4,10,6),
                     (3,4,104,16),(1,5,352,7),(1,7,2028,15)]:
        a,b=automaton(p,q)
        assert (a,b)==(s,k)
        brute_k=max(brute(p,q,n) for n in (2,4,6))
        assert brute_k<=b
        print("weights",p,q,"states",a,"K",b,"brute through 6",brute_k,flush=True)
    blocks()
    screen()
