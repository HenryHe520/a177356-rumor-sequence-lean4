"""Exact integer checks of the greedy interval and separation arguments."""
from collections import Counter
from itertools import groupby
from random import Random


def split(r,n):
    return (2*r,) if 2*r<=n else (n,2*r-n)


def greedy_last(k,n):
    # y=k/2^n. Test for an exact greedy word ending at n.
    for j in range(1,n+1):
        w=j<<(n-j)
        if k>=w:
            k-=w
            if not k:
                return j==n
    return False


def widths(N=23):
    row=[2]
    units=set()
    total=0
    exact=0
    for n in range(1,N+1):
        assert row[0]==(n-1 if n>1 else 2)
        assert row[-1]==n+1 and sum(row)==2**n
        atoms=[0]
        s=0
        for r in row:
            if 2*r>n: atoms.append(s+n)
            s+=2*r
        atoms.append(s)
        if n<=15:
            direct=[k for k in range(1,2**(n+1)) if greedy_last(k,n)]
            assert direct==atoms[1:-1]
            exact+=2**(n+1)-1
        D=max(y-x for x,y in zip(atoms,atoms[1:]))
        if n>=3:
            l=n.bit_length()-1
            P=1<<l
            j=n-l
            small=[tuple(g) for small,g in groupby(row,key=lambda r:2*r<=n) if small]
            assert all(len(g)==1 or g==(n+1-P,P//2) for g in small)
            pair=(n<=2*P-2 and j in units)
            assert pair==any(len(g)==2 for g in small)
            assert (D==4*n-P) if pair else (D<=3*n-2)
            print('n',n,'atoms',len(atoms)-2,'gap',D,'adjacent small',pair)
        total+=len(row)
        prev=len(row)
        row=[a for r in row for a in split(r,n)]
        if 1 in row: units.add(n)
        assert len(row)==prev+len(atoms)-2
    print('parent intervals',total,'direct dyadic checks',exact)


def extremal():
    for a in range(2,15):
        k=(1<<a)-1
        H=4*k+a
        j,e=divmod((1<<H)+k*(1<<k)-1,(1<<k)+1)
        l=H-k-1
        n=j+l
        start=j-H+1
        assert e==0 and (1<<l)<=n<=2*(1<<l)-2
        r=start
        for m in range(start+1,j+1):
            b,r=divmod(2*r,m)
            assert r>0 and b==int(m!=j-k)
        assert r==1 and j%2
        # Avoid floating-point rounding of the limit. The positive
        # shortfall 7/2-D_n/n is (2P-n)/(2n).
        assert 0 < ((1<<(l+1))-n)*(1<<k) < 2*n
        print('family a',a,'k',k,'trajectory length',H-1,'n bits',l+1,'last',r)


def transfers():
    rnd=Random(177356)
    tests=0
    for s in [8,9,15,16,17,31,32,33,64,100,128,512,1024,10000,2**24]:
        h=s.bit_length()-2
        for _ in range(60):
            v=Counter()
            for _ in range(10):
                # Add a random integral vector with zero first moment.
                x,y=rnd.sample(range(1,s+3),2)
                c=rnd.randrange(-29,30)
                v[x]+=y*c
                v[y]-=x*c
            w=sum(abs(z) for z in v.values())
            for j in range(s+1,s+h+1):
                nxt=Counter()
                born=0
                for x,b in v.items():
                    if 2*x>=j: born+=b
                    for y in split(x,j): nxt[y]+=b
                v=nxt
                assert sum(x*b for x,b in v.items())==0
                assert abs(born)<=2*w
                assert sum(abs(b) for b in v.values())<=(1+2*(j-s))*w
                tests+=1
    print('signed transfers',tests)


if __name__=='__main__':
    widths()
    extremal()
    transfers()
