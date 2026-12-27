"""Exact checks for the two-sided formula and the simultaneous partitions."""
from collections import Counter, defaultdict
from itertools import product
from check_first_cell import first,table

def row(n,X,e):
    i=n+1
    Y=Counter()
    for v,c in X.items():
        w=2*v+e
        for u in (w,w-i):
            if 0<=u<=i:Y[u]+=c
    return Y

def two_sides():
    count=0
    centers=0
    for n in range(3,92):
        for v in range(1,n):
            x=v
            right=Counter({v:1})
            left=Counter({v-1:1})
            A=C=0
            for i in range(n+1,n+151):
                C+=2*x==i+1
                A+=2*x==i
                x=2*x-i*(2*x>i)
                right=row(i-1,right,0)
                left=row(i-1,left,1)
                expect=Counter({x:1})
                if A:expect[0]+=A
                assert right==expect
                expect=Counter({x-1:1}) if not C else Counter()
                if C:
                    expect[x-1]+=2**(C-1)
                    expect[i+1-x]+=2**(C-1)
                assert left==expect
                count+=1
                centers+=C>0
    print('left and right rows, rows after center',count,centers)

def pairs(n,word,full):
    X={v:1<<v for v in range(n+2 if full else n)}
    for i,e in enumerate(word,n+1):
        Y={}
        for v,mask in X.items():
            w=2*v+e
            a=w-i
            if w<i+2*full:Y[w]=Y.get(w,0)|mask
            if 0<=a<i+2*full:Y[a]=Y.get(a,0)|mask
        X=Y
    A=[0]*(n+2 if full else n)
    for b in X.values():
        z=b
        while z:
            j=(z&-z).bit_length()-1
            z&=z-1
            A[j]|=b
    return A

def endpoints():
    total=diff=0
    for n,r in [(32,1),(67,2),(129,3),(269,4),(521,5)]:
        for full in (False,True):
            for pre in product(range(4),repeat=1):
                left=pairs(n,pre+(0,)*r,full)
                right=pairs(n,pre+(3,)*r,full)
                both=[a|b for a,b in zip(left,right)]
                diff+=sum(x!=y for x,y in zip(left,right))
                for tail in product(range(4),repeat=r):
                    actual=pairs(n,pre+tail,full)
                    assert all((x&y)==x for x,y in zip(actual,both))
                    total+=len(actual)
    print('endpoint rows, different left and right rows',total,diff)

def total_counts():
    count=0
    for n in range(7,53):
        table.cache_clear()
        for E in product(range(4),repeat=4):
            u=loss=0
            for j,e in enumerate(E):
                s=n+j
                loss+=table(s,j)[(u-(s if e<2 else -1))%(1<<j)]
                u=2*u+e
                T=table(s+1,j+1)
                assert sum(T[(u-z)%(1<<(j+1))] for z in range(s+1))==n+loss
                count+=1
    print('window equalities',count)

if __name__=='__main__':
    two_sides()
    endpoints()
    total_counts()
