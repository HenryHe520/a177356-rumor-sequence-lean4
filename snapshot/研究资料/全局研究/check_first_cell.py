"""First possible fork, inverse counts and the critical correction."""
from collections import Counter
from functools import cache

def first(n,v):
    j=0
    while True:
        j+=1
        i=n+j
        c=i-2*v
        if 0<=c<(1<<j):return j,v
        v=i-c-i*(c<0)

def directly(n,v):
    row={1:v}
    for j in range(1,n.bit_length()+4):
        new={}
        bad=[]
        i=n+j
        for a,x in row.items():
            for e in [0,1]:
                if 2*x+e==i:bad.append(a*2+e)
                new[a*2+e]=(2*x+e)%i
        if bad:
            assert len(bad)==1
            return j,(i-(bad[0]-(1<<j)))//2
        row=new
    raise AssertionError

@cache
def table(s,h):
    a=Counter({0:1})
    for p in range(h):
        a+=Counter({(x+((s-p)<<p))%(1<<h):w for x,w in a.items()})
    return a

def predicted(n):
    J=Counter()
    bad=0
    for h in range(n.bit_length()+2):
        s=n+h
        size=1<<h
        L=max(1,(s+3-2*size)//2)
        R=min(s-size,(s+1)//2)
        if R<L:continue
        T=table(s,h)
        for d in range(L,R+1):
            J[h+1,d]=T[-d%size]
        for p in range(1,h):
            d=s+2-size-(1<<p)
            if L<=d<=R:
                k=h-p
                q=table(n+k,k)[(1<<k)-1]
                J[h+1,d]-=q
                bad+=q
                assert J[h+1,d]>=0
    return +J,bad

def audit():
    checked=cases=loss=0
    for n in list(range(3,1200))+[2**k+i for k in range(11,16) for i in (-k,0,k,123)]:
        table.cache_clear()
        J,bad=predicted(n)
        loss+=bad
        actual=Counter(first(n,v) for v in range(1,n+1))
        if n<=110:assert actual==Counter(directly(n,v) for v in range(1,n+1))
        assert actual==J,(n,actual-J,J-actual)
        H=n.bit_length()-1
        D=n-(1<<H)+H+2
        defects=sum(table(n+k,k)[(1<<k)-1] for k in range(1,H-1) if D<<k<=1<<H)
        by=Counter()
        for (j,v),count in J.items():by[j]+=count
        for j in range(1,H):assert by[j]==1<<(j-1)
        assert by[H]==(1<<(H-1))-defects,(n,by[H],defects)
        if n>=1024:print(n,H,defects,by[H],by[H+1],by[H+2],len(J),bad)
        cases+=1
        checked+=n
    print('layers, starting points, subtractions',cases,checked,loss)

if __name__=='__main__':audit()
