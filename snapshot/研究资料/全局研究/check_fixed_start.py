"""Direct physical trajectories, and exact counts on entire low-bit periods."""
import numpy as np
from collections import Counter
from functools import lru_cache

def odd_word_levels(h):
    for x in range(1,1<<h,2):
        w=sum(i*(x&(1<<i)) for i in range(h))
        yield w,pow(x,-1,1<<h)

@lru_cache(None)
def table(h,end):
    q=1<<h
    t=Counter(((w-end)*inv)%q for w,inv in odd_word_levels(h))
    return tuple(t[i] for i in range(q))

def real():
    tests=starts=joined=0
    for T in range(258,610):
        for g in range(4):
            v=np.arange(1,T-g+1,dtype=np.int64)
            for m in range(T-g+1,T+1):v=(2*v)%m
            paths=[v]
            for m in range(T+1,T+8):paths.append((2*paths[-1])%m)
            for y in range(1,15):
                starts+=len(v)
                prior=paths[0]==y
                for j in range(1,8):
                    if (1<<j)*(y+(1<<g))*2>T:break
                    match=paths[j]==(y<<j)
                    assert not np.any(prior&~match)
                    actual=np.count_nonzero(match&~prior)
                    q=1<<(j+g)
                    t=table(j+g,y<<j)
                    assert actual==t[(T+j)%q]
                    assert actual==table(j+g,(y%(1<<g))<<j)[(T+j)%q]
                    tests+=1
                    joined+=actual
                    prior=match
    print("true first-join checks, (T,g,y,earlier start) cases, first joins",tests,starts,joined,flush=True)

def conditional():
    checks=0
    for h in range(2,11):
        q=1<<h
        j=np.arange(q)
        for i,r,k,t in ((0,0,0,0),(1,0,2,0),(3,2,5,6),(5,8,5,8),(0,1,7,1)):
            x=np.take(table(h,r),(j+i)%q)
            y=np.take(table(h,t),(j+k)%q)
            u=np.take(table(h-1,r),(j+i)%(q//2))
            v=np.take(table(h-1,t),(j+k)%(q//2))
            assert np.array_equal((x-u)[:q//2],-(x-u)[q//2:])
            for depth in range(1,h):
                err=x*y-u*v-(x-u)*(y-v)
                z=err.reshape(-1,1<<depth).sum(axis=0)
                assert not z.any()
                checks+=len(z)
    print("conditional product identities",checks,flush=True)

def period(h):
    Q=1<<h
    count=np.zeros(Q,dtype=np.int32)
    # Each odd word labels exactly one admissible layer for each fixed end.
    # Here y=1 and g=1. Shift low (h-1)-test counts by lifting the phase.
    for base in range(0,Q,1<<18):
        x=np.arange(base+1,min(base+(1<<18),Q),2,dtype=np.uint64)
        inv=np.ones_like(x)
        for _ in range(5):
            inv*=2-x*inv
        W=np.zeros_like(x)
        for i in range(1,h):
            W+=i*(x&(1<<i))
        T=((W-(Q>>1))*inv-(h-1))&(Q-1)
        assert np.all((x*inv)&(Q-1)==1)
        np.add.at(count,T.astype(np.intp),1)
    assert int(count.sum())==Q//2
    return count

def periods(H):
    print("one row earlier, y=1: H phase_count miss_count miss_rate H^2*rate mean quantiles(.1,.5,.9)")
    cum=np.zeros(2,dtype=np.int32)
    for h in range(2,H+2):
        new=period(h)
        if h<=10:
            ref=np.array(table(h,1<<(h-1)))
            assert np.array_equal(new,np.roll(ref,1-h))
        cum=np.tile(cum,2)+new
        assert 2*int(cum.sum())==(h-1)*len(cum)
        miss=np.count_nonzero(cum==0)
        p=miss/len(cum)
        print(h-1,len(cum),miss,"%.8f %.5f"%(p,p*(h-1)**2),cum.mean(),
              *(int(q) for q in np.quantile(cum,[.1,.5,.9],method="lower")),flush=True)

if __name__=='__main__':
    real()
    conditional()
    periods(21)
