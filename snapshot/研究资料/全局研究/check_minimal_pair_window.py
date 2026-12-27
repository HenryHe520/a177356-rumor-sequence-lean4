"""Shortest universal two-path word window, starting from positive even states at M.
Only integer calculations. Horizontal digit order is earliest digit first.
"""
from pathlib import Path
from functools import lru_cache
from time import monotonic
import argparse


def W(x,n):
    assert 0<=x<1<<n
    return sum((n-j)<<j for j in range(n) if (x>>j)&1)


def power_dp(k):
    """For k a power of 2, count all pairs at the borderline by the small-layer DP."""
    assert k>=4 and k&(k-1)==0
    q=k+1-(k.bit_length()-1)
    total=0
    nr=0
    first=None
    for r in range(2,k+1,2):
        if (Path(__file__).parent/'pause_replay.flag').exists():
            raise InterruptedError()
        # (small residual, difference carry) -> count, one example of X and Y
        states={(2*r-b*(k+1), b):(1,0,b) for b in range(2)
                if 1<=2*r-b*(k+1)<=k+2}
        for i in range(1,k+1):
            if not states:break
            new={}
            n=k+i+1
            for (z,d),(cnt,x,y) in states.items():
                for b in range(1+(i<q)):
                    zp=2*z-n*b if i<q else z
                    if not 1<=zp<=n+1:continue
                    for a in range(1+(i<k)):
                        dp=2*d+b-i*a
                        if dp<0 or dp>2*k+3:continue
                        # The unrevealed part of W can be at most its full 1-tail.
                        if dp>i+2:continue
                        key=zp,dp
                        new[key]=new.get(key,(0,0,0))[0]+cnt,2*x+a,2*y+b if i<q else y
            states=new
        hits=0
        for (z,d),(cnt,x,y) in states.items():
            if d!=k+2-r:continue
            assert x%2==0 and W(x,k)==k*y-d
            hits+=cnt
            if first is None:first=(x,y,r,z)
        total+=hits
        nr+=hits>0
    return total,nr,first


def power_independent(k):
    # Work forward with Y only, then backward with X via exact halves.
    assert k>=4 and k&(k-1)==0
    q=k+1-(k.bit_length()-1)
    @lru_cache(maxsize=None)
    def ways(i,v):
        if v<0:return 0
        if not i:return int(v==0)
        return sum(ways(i-1,w//2) for w in (v,v-i) if not w%2)
    total=nr=0
    for r in range(2,k+1,2):
        states=[(r,0)]
        for i in range(k+1,k+q+1):
            states=[(2*x-b*i,2*y+b) for x,y in states for b in (0,1)
                    if 1<=2*x-b*i<=i+1]
        hits=sum(ways(k-1,(k*y+r-k-2)//2) for x,y in states)
        total+=hits
        nr+=hits>0
    return total,nr


def verify_pair(k,q,x,y):
    # X and Z share exactly one zero; X is complemented at the second window.
    M=1<<(k+1)
    z=(1<<k)-2-x
    assert x%2==0 and z>=0 and x&z==0
    def walk(r,v):
        for i,b in enumerate(v,M+1):
            r=2*r-b*i
            assert 1<=r<=i+1
            yield r
    v=[(x>>j)&1 for j in reversed(range(k))]+[1-((y>>j)&1) for j in reversed(range(q))]
    w=[(z>>j)&1 for j in reversed(range(k))]+[(y>>j)&1 for j in reversed(range(q))]
    assert not any(a and b for a,b in zip(v,w))
    a=list(walk(2*x+2,v))
    b=list(walk(2*z+2,w))
    assert a[k-1]!=b[k-1] and a[k-1]+b[k-1]!=M+k+2
    assert a[-1]+b[-1]==M+k+q+2+(k<<q)


def obstruction(k):
    # The largest q with 2^q k strictly below M.
    q=k+1-k.bit_length()
    x=((1<<(q-1))-1)<<(k-q+1)
    y=(1<<q)-q-1
    verify_pair(k,q,x,y)


def small_exhaust(k,shorter=0):
    """Exhaust the first window by assigning each position to neither, X or Z."""
    M=1<<(k+1)
    q=k+1-(k-1).bit_length()-shorter
    count=0
    for x in range(1<<k):
        z=mask=(1<<k)-1-x
        while True:
            a=M-W(x,k)
            b=M-W(z,k)
            if a!=b and a+b!=M+k+2 and (a+b-M-k-2)<<q<=M+k+q:
                states=[(a,b)]
                for m in range(M+k+1,M+k+q+1):
                    states=[(2*r-m*i,2*s-m*j) for r,s in states
                            for i,j in ((1,0),(0,1),(0,0))
                            if 1<=2*r-m*i<=m+1 and 1<=2*s-m*j<=m+1]
                count+=len(states)
            if not z:break
            z=(z-1)&mask
    return count


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--last',type=int,default=9)
    args=p.parse_args()
    for k in range(8,1001):
        obstruction(k)
    print('explicit pairs for k=8..1000 checked',flush=True)
    for k in range(4,11):
        ct=small_exhaust(k)
        print('small exhaustive k',k,'count',ct,flush=True)
        if not k&(k-1):
            assert ct==power_dp(k)[0] and small_exhaust(k,1)>0
        else:assert ct>0
    for j in range(2,args.last+1):
        k=1<<j
        start=monotonic()
        count,nr,ex=power_dp(k)
        q=k+1-j
        if ex:
            x,y,r,z=ex
            verify_pair(k,q,x,y)
        if k<=256:assert power_independent(k)==(count,nr)
        print('k',k,'pairs',count,'small starts',nr,'first (r,end)',ex[2:] if ex else None,
              'window',k+q+int(bool(count)),'sec',round(monotonic()-start,3),flush=True)
    print('OK')
