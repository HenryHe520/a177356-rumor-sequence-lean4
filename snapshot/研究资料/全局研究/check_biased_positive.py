"""Exact enumeration of the subprobability kernels, and tests of positive sums."""
from collections import Counter
from itertools import product
import numpy as np


def ff(n, word):
    return sum((n-i)*(x << i) for i, x in enumerate(word))


def words(groups=2,D=3):
    # p=2/5, conditioned on <=1 one in each 3-bit e' block.
    for ee in product([0,1,2,4], repeat=groups):
        weight=1
        for e in ee:
            weight*=2 if e else 3
        val=sum(e << (D*j) for j,e in enumerate(ee))
        for b in range(1<<(D*groups)):
            d=tuple(((b>>i)&1)+((val>>i)&1)-1 for i in range(D*groups))
            yield d,weight


def verify_kernel():
    # Each group has total weight 9 for e', 8 for b.
    allw=list(words())
    W=72**2
    assert sum(w for _,w in allw)==W
    groups=list(words(1))
    pairs=0
    aff=0
    for low,high in product(range(3),repeat=2):
        def event(d,v):
            return [True,1 in d,d[0]==0 and d[2]!=-1][v]
        use=[(d,w) for d,w in allw if event(d[:3],low) and event(d[3:],high)]
        for h in range(1,7):
            Q=1<<h
            valid=sum(w for d,w in use if d[0])
            total=0
            for n in range(40,40+Q):
                atom=Counter()
                for d,w in use:
                    atom[-ff(n,d[:h])%Q]+=w
                total+=atom[Q-1]
                if h<=3:continue
                for z in (0,-1,1,-n,n+1):
                    direct=Q*atom[z%Q]
                    glued=0
                    for d,w in groups:
                        if not event(d,low):continue
                        x=ff(n,d)+z
                        if x%8:continue
                        assert abs(x//8)<=n-2
                        x//=8
                        for t,r in groups:
                            if event(t,high) and (x+ff(n-3,t[:h-3]))%(1<<(h-3))==0:
                                glued+=Q*w*r
                    assert direct==glued
                    pairs+=1
            assert total==valid
            aff+=1
    print("kernels, period identities, integer gluing comparisons",len(allw),aff,pairs)


def verify_carries():
    from fractions import Fraction
    p=Fraction(2,5)
    count=0
    mx=0
    for h in range(1,10):
        for a in range(1<<h):
            Z=a&1
            M=Fraction(0)
            for i in range(h):
                M+=p*Z
                bit=(a>>i)&1
                nex=(a>>(i+1))&1
                Z=(1-Z)*(bit^nex)+Z*(p if nex else 1-p)
            assert M+p/(1+p)*(Z-(a&1))<=h*p/(1+p)
            # Direct comparison over all conditioned b=v+A mod 2^h
            Q=1<<h
            exact=sum((((v+a)&~v)&(Q-1)).bit_count()*3**v.bit_count()*2**(h-v.bit_count())
                      for v in range(Q))
            assert M*5**h==exact
            mx=max(mx,float(M/h))
            count+=1
    print("carry comparisons",count,"largest finite mean",mx)


def verify_lifts():
    err=0
    total=0
    # Verify formula for deleting factors on two arbitrary sites and testing separated sites.
    for h in range(3,9):
        q=1<<h
        n=np.arange(q)[:,None]
        theta=np.arange(1,q,2)[None,:]
        f=[np.cos(np.pi*(((n-h+i)*theta)%(1<<i))/(1<<i))**2 for i in range(1,h+1)]
        for mask in range(q):
            if mask.bit_count()>2:continue
            w=np.prod([z for i,z in enumerate(f) if (mask>>i)&1==0],axis=0)
            for t in range(0,q,4):
                if t&(t<<1) or t&(mask|mask<<1):continue
                both=w.copy()
                for i,z in enumerate(f):
                    if t>>i&1:both*=z
                target=2**(mask.bit_count()-1)*(.75**t.bit_count())
                err=max(err,abs(both.sum()/q-target))
                total+=1
    assert err<1e-11
    print("deleted spectrum identities",total,"max error",err)

def table(u,n,gap):
    # Value at i is the number of free nonrepeat positions before first 2, capped at gap.
    val=np.full(2*n+4,-1,dtype=np.int16)
    val[n+1]=0
    choices=[]
    for i in range(n,u,-1):
        best=np.full(2*i+2,-1,dtype=np.int16)
        choice=np.full(len(best),-1,dtype=np.int8)
        for a in range(3):
            lo=1+i*a//2
            hi=min(2*i+1,(len(val)-1+i*a)//2)
            nxt=val[2*lo-i*a:2*hi-i*a+1:2]
            cost=np.where(nxt>=0,np.minimum(gap,nxt+1),-1) if a<2 else np.where(nxt>=gap-1,0,-1)
            sl=slice(lo,hi+1)
            improve=cost>best[sl]
            choice[sl][improve]=a
            best[sl]=np.maximum(best[sl],cost)
        choices.append(choice)
        val=best
    return choices[::-1]


def check_expansion(u,n,gap):
    rows=table(u,n,gap)
    y=np.arange(1,u+2,dtype=np.int32)
    if (rows[0][y]<0).any():
        return False,int((rows[0][y]<0).sum())
    arows=[]
    for i,row in enumerate(rows,u+1):
        a=row[y]
        assert (a>=0).all()
        arows.append(a)
        y=2*y-i*a.astype(np.int32)
        assert (y>=1).all() and (y<=2*i+3).all()
    assert (y==n+1).all()
    arows.append(np.full_like(y,2))
    when=np.full_like(y,-gap)
    turn=np.zeros_like(y)
    sides=[[],[]]
    for i,a in enumerate(arows,u+1):
        assert ((a!=2)|(i-when>=gap)).all()
        when[a==2]=i
        for k in (0,1):
            sides[k].append(((a==2)|((a==1)&((turn&1)==k))).astype(np.int32))
        turn+=a==1
    for side in sides:
        rest=np.zeros_like(y)
        for i,bit in zip(range(n+1,u,-1),side[::-1]):
            assert ((bit==1)|(rest<i)).all()
            rest=(rest+i*bit)//2
        assert (rest<u).all()
    return True,int(np.sum(np.stack(arows)==2,axis=0).max())


if __name__=='__main__':
    verify_kernel()
    verify_carries()
    verify_lifts()
    ok=0
    for u in [255,1023,4095,16383,65535]:
        for length in range(8,601,8):
            works,num=check_expansion(u,u+length,7)
            if works:
                print("start,last,roots,gap,max repeats",u,u+length+1,u+1,7,num,flush=True)
                ok+=u+1
                break
        else:
            print("uncovered in tested lengths",u,num)
    print("total verified roots",ok)
