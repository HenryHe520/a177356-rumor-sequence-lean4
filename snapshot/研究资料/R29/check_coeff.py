"""Check integer identities and GF(2) triangular elimination independently of Lean."""
from collections import Counter
from functools import lru_cache
from itertools import product

@lru_cache(None)
def columns(t,x,h):
    states=Counter({x:1})
    out=[(states[0],states[1])]
    for n in range(t+1,t+h+1):
        nxt=Counter()
        for a,count in states.items():
            for b in (0,1):
                v=2*a-b*n
                if 0<=v<=n+1:
                    nxt[v]+=count
        states=nxt
        out.append((states[0],states[1]))
    return tuple(out)

def direct():
    n=0
    for t in range(1,18):
        for h in range(11):
            weights=Counter(sum(b*(t+i)*2**(h-i) for i,b in enumerate(w,1))
                            for w in product((0,1),repeat=h))
            for x in range(1,t+2):
                assert columns(t,x,10)[h]==tuple(weights[2**h*x-a] for a in (0,1))
                n+=1
    print('Direct product checks:',n)

def solve(t,x,h):
    raw=columns(t,x,h)
    p=z=x
    units=[]
    d=[]
    true_hits=0
    consistent=True
    for i in range(1,h+1):
        m=t+i
        z=(2*z)%m
        true_hits+=2*p==m
        p=2*p if 2*p<=m else 2*p-m
        # Integer identities, retaining multiplicities at each upper seed.
        A,B=raw[i]
        bill0=bill1=0
        for j in units:
            a,b=columns(t+j,t+j+1,h)[i-j]
            bill0+=a
            bill1+=b
        assert A==bill0+true_hits and B==bill1+(p==1)
        if p==1:units.append(i)
        # The elimination below sees only parities, including at the upper seeds.
        c0,c1=A%2,B%2
        for j in d:
            a,b=columns(t+j,t+j+1,h)[i-j]
            c0^=a%2
            c1^=b%2
        if c1:d.append(i)
        assert d==units and c0==true_hits%2
        consistent &= c0==0
        assert consistent==(z!=0)
        yield (m,A,B,bill0,true_hits,c0,consistent)

def main():
    direct()
    h=192
    total=0
    for t in range(1,97):
        for x in range(1,t+1):
            for _ in solve(t,x,h): total+=1
        columns.cache_clear()
    print('Both integer columns, forced unit bits and survival equivalence:',total,'horizons')
    for t,x,stop,watch in [(207,1,12230,{219,230,12230}),
                             (4926,2464,6936,{4927,5448,5531,6936}),
                             (32,2,392,{79,235,392})]:
        print('Seed',t,x,'rows m,A,B,bill0,hits,parity,compatible')
        for row in solve(t,x,stop-t):
            if row[0] in watch:print(row)
        columns.cache_clear()
    print('PASS independent coefficient tests')
if __name__=='__main__':main()
