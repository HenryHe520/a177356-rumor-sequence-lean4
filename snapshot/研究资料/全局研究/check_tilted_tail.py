"""Finite checks for ordered odd histories and the variance seen from the top."""
from fractions import Fraction as F
from random import Random
from collections import Counter
from math import exp
from check_grouped_law import W
import numpy as np


def history(t,r,j):
    q=1<<j
    answer=np.zeros(q,dtype=np.int32)
    for x in range(1,q,2):
        answer[((W(x)-r)*pow(x,-1,q)-t)%q]+=1
    return answer


def variance(s,d):
    h=1<<d
    counts=Counter((s*x-W(x))%h for x in range(h))
    v=sum((counts[i]-counts[i^(h//2)])**2 for i in range(h))
    return F(v,4*h)


def identities():
    rnd=Random(919)
    cnt=0
    for h in range(4,11):
        a=2
        r=[0]+[rnd.randrange(30)*2 for _ in range(h)]
        ar={i:[history(i,r[i],j) for j in range(1,i+1)] for i in range(1,h+1)}
        for j in range(2,h+1):
            n=1<<(j-1)
            for i in range(j,h+1):
                b=ar[i][j-1]
                assert np.array_equal(b[:n]+b[n:],2*ar[i][j-2])
        for s in range(1<<a):
            v=[[variance(s+i-u+a,a) for u in range(i+1)] for i in range(h+1)]
            for i in range(a+1,h+1):
                theta=[F(0)]*(i+1)
                theta[-1]=F(1,2*i)
                for j in range(i,a,-1):
                    theta[j-1]=1/(1/theta[j]+v[i][j]/2)
                assert [v[i][i-k] for k in range(i)]==[v[h][h-k] for k in range(i)]
                for t in range(a,i+1):
                    w=F(1,i)
                    for j in range(t,a,-1):
                        assert theta[j]-theta[j-1]==theta[j-1]*theta[j]*v[i][j]/2
                        w*=1-theta[j]*v[i][j]
                        assert w>=0
                        cnt+=1
                    assert w<=(theta[a]/theta[t])**2/i
    print("conditional martingale, common variance and exact coefficient checks",cnt)


def area_and_group():
    # Reconstruct every group's descendants independently using P.
    groups=0
    total=0
    for h in range(4,11):
        t=(3*h)//5
        m=h-t
        for r in [0,2,1<<h-1,6]:
            expected=[history(2,r,t+k) for k in range(m+1)]
            got=np.zeros((m+1,1<<h),dtype=np.int32)
            for u in range(1,1<<t,2):
                s=((W(u)-r)*pow(u,-1,1<<t)-2)%(1<<t)
                for b in range(1<<m):
                    a=s+2
                    v=(-r-(a*u-W(u)))//(1<<t)-u*b
                    assert (a*u-W(u)+r)%(1<<t)==0
                    num=s+(b<<t)
                    for k in range(m+1):
                        got[k,num]+=sum(((a-t)*X-W(X)-v)%(1<<k)==0 for X in range(1<<k))
                    groups+=1
            for k in range(m+1):
                assert np.array_equal(got[k],np.tile(expected[k],1<<(m-k)))
                total+=1<<h
    print("descendant groups and aggregate checks",groups,total)


def tails(q):
    # Enumerate one complete period, grouped by the first four bits of T.
    m=4
    for g,y in [(1,1),(3,5),(q//3,1)]:
        H=q-g
        closed=np.ones(1<<q,dtype=bool)
        for j in range(H,0,-1):
            d=g+j
            if d<=14:
                this=history(j,y<<j,d)>0
            else:
                n=1<<d
                x=np.arange(1,n,2,dtype=np.int64)
                w=np.zeros_like(x)
                for l in range(1,d):
                    w+=(x&(1<<l))*l
                inv=x.copy()
                for _ in range(5):
                    inv=(inv*(2-x*inv))%(1<<d)
                this=np.zeros(n,dtype=bool)
                this[((w-(y<<j))*inv-j)%n]=True
            closed.reshape(-1,1<<d)[:,this]=False
            if j in [1,2,4,6,8,12,H]:
                a=closed.reshape(-1,1<<m).mean(axis=0)
                print("Q,g,y,J",q,g,y,j,"min mean max across T mod 16, ratio squared",
                      *(round(x,7) for x in [a.min(),a.mean(),a.max(),((j+g)/q)**2]))


if __name__=="__main__":
    identities()
    area_and_group()
    tails(20)
