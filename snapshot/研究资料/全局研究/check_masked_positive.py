"""Finite checks via positive remainders. No real or Fourier estimates are used."""
import numpy as np
import itertools
from math import comb


def table(u,n,D,cap):
    # suffix cost after processing i. Count repeats until the next group boundary
    # if inside a group, or zero at a boundary. The final single 2 is separate.
    fail=10000
    assert u%D==n%D==0 and 1<=cap<D and n>u and n%2==1
    levels=[]
    p=np.full(2*n+4,fail,dtype=np.int32)
    p[n+1]=0
    for i in range(n,u,-1):
        k=np.arange(1,2*i+2,dtype=np.int32)
        best=np.full(2*i+2,fail,dtype=np.int32)
        digit=np.full(len(best),-1,dtype=np.int8)
        for a in (0,1,2):
            dest=2*k-i*a
            yes=(dest>0)&(dest<len(p))
            idx=k[yes]
            count=p[dest[yes]]+int(a==2)
            use=(count<best[idx])&(count<=cap)
            best[idx[use]]=count[use]
            digit[idx[use]]=a
        if (i-1)%D==0:best[best!=fail]=0
        levels.append(digit)
        p=best
    return levels[::-1]


def brute():
    tested=0
    for D in range(2,7):
        for cap in range(1,D):
            for u in (D,2*D):
                for n in (u+D,u+2*D):
                    if n%2==0 or n-u>10:continue
                    digits=table(u,n,D,cap)
                    target=set()
                    for a in itertools.product(range(3),repeat=n-u):
                        tested+=1
                        if any(a[j:j+D].count(2)>cap for j in range(0,n-u,D)):continue
                        num=n+1+sum(i*x*2**(n-i) for i,x in enumerate(a,u+1))
                        if num%(2**(n-u))==0:target.add(num>>(n-u))
                    assert target==set(np.flatnonzero(digits[0]>=0).tolist())
    print("checked words",tested,flush=True)


def run(u,D,cap):
    assert 100*sum(comb(D,j) for j in range(cap+1))>=99*(1<<D)
    for n in range(u+D,u+31*D,D):
        if n%2==0:continue
        from check_greedy_sum import table as runs
        R=max(j for j in range(1,10) if D-D//(j+1)<=cap)
        R=min(R,max(1,(u.bit_length()-4)//2))
        cost=runs(u,n+1,R)
        if np.all(cost[0][1:u+2]<=R):break
    else:raise AssertionError((u,D,cap))
    y=np.arange(1,u+2,dtype=np.int32)
    cnt=np.zeros_like(y)
    total=np.zeros_like(y)
    ones=np.zeros_like(y)
    arows=[]
    largest=0
    for i in range(u+1,n+1):
        a=np.full_like(y,-1)
        for j in range(3):
            z=2*y-j*i
            future=cost[i-u]
            ok=(z>0)&(z<len(future))&(a<0)
            idx=np.flatnonzero(ok)
            val=future[z[idx]]
            best=cost[i-u-1][y[idx]]
            good=(val<=R)&((val+1==best) if j==2 else (best==0))
            a[idx[good]]=j
        assert a.min()>=0
        cnt+=a==2
        total+=a==2
        if i%D==0:
            largest=max(largest,int(cnt.max()))
            assert largest<=cap
            cnt.fill(0)
        y=2*y-i*a.astype(np.int32)
        assert (y>0).all() and (y<=2*i+3).all()
        arows.append(a)
    assert (y==n+1).all()
    arows.append(np.full_like(y,2))
    halves=[[],[]]
    for a in arows:
        for k in range(2):
            halves[k].append(((a==2)|((a==1)&((ones&1)==k))).astype(np.int32))
        ones+=a==1
    for b in halves:
        rest=np.zeros_like(y)
        for i in range(n+1,u,-1):
            bit=b[i-u-1]
            assert ((bit==1)|(rest<i)).all()
            rest=(rest+i*bit)//2
        assert (rest<u).all()
    print("D,cap,u,last,roots,max_in_group,max_total",D,cap,u,n+1,len(y),largest,int(total.max()+1),flush=True)
    if u==110:
        print("two sets for r=u",[[u+j+1 for j,b in enumerate(row) if b[u-1]] for row in halves])
    return len(y)


def small_gap():
    u,n,D,c=110,121,11,9
    for n in range(u+D,u+30*D,2*D):
        dp=table(u,n,D,c)
        if (dp[0][1:u+2]>=0).all():break
    for r in range(1,u+2):
        y=r
        a=[]
        for i,row in enumerate(dp,u+1):
            x=int(row[y])
            if x<0:break
            a.append(x)
            y=2*y-i*x
        if len(a)!=n-u:continue
        assert y==n+1
        a.append(2)
        for k in range(2):
            digits=[int(x==2 or (x==1 and a[:i].count(1)%2==k)) for i,x in enumerate(a)]
            tail=0
            for i in range(n+1,u,-1):
                b=digits[i-u-1]
                if b==0 and tail>=i:
                    print("count-only split fails",u,r,n+1,a,k,i,tail,flush=True)
                    return
                tail=(tail+i*b)//2
    raise AssertionError("missing finite warning")

if __name__=="__main__":
    brute()
    small_gap()
    print("total roots",sum(run(*p) for p in [(110,11,9),(1100,11,9),(11000,11,9),(15000,15,12),(23000,23,17),(46000,23,17),(62000,31,22)]))
