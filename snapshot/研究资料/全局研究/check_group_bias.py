"""Formal group discrepancy, conditional second moments, and physical row checks."""
from collections import Counter,defaultdict
from math import sqrt
import numpy as np
from check_switches import words

tests=Counter()
def group_stats(h):
    n=1<<h
    x=np.arange(n)
    W=np.array(words(h))
    ts=np.zeros(7)
    chunk=max(1,min(n,1_048_576//n))
    for s0 in range(0,n,chunk):
        val=(np.arange(s0,s0+chunk)[:,None]*x-W)%n+np.arange(chunk)[:,None]*n
        keys=val.flatten()
        a=np.argsort(keys,kind='stable')
        cells,first,num=np.unique(keys[a],return_index=True,return_counts=True)
        y=a%n
        rank=np.arange(len(a))-np.repeat(first,num)
        u=rank*n-y*np.repeat(num,num)
        dif=1+(np.maximum.reduceat(u,first)-np.minimum.reduceat(u,first))/n
        D=dif/num
        b=np.add.reduceat(1-2*(y>=n//2).astype(np.int64),first)
        assert np.all(abs(b)/2<=dif+1e-9)
        assert np.all(dif>=1) and np.all(D<=1+1e-8)
        ts+=np.array([num.sum(),(b*b).sum(),(num*num).sum(),
                      *(np.sum(num*D**q) for q in (1,2,4,8))])
        tests['formal points']+=len(a)
        tests['formal groups']+=len(num)
    assert ts[0]==n*n and 2*ts[1]==n*n and ts[2]*2==(2+h)*n*n
    print('h',h,'mean D^1,2,4,8',*(round(float(v/ts[0]),8) for v in ts[3:]),flush=True)

def signed_table(h,s):
    n=1<<h
    w=words(h)
    z=[0]*n
    for x in range(n):
        z[(s*x-w[x])%n]+=1-2*(x>=n//2)
    assert all(z[i]==-z[i+n//2] for i in range(n//2))
    return z

def conditional(h,b):
    l=h-b
    M=1<<l
    m=1<<b
    F=words(l)
    allz=[signed_table(b,s) for s in range(m)]
    D=0
    for s in range(M):
        y=allz[(s-l)%m]
        corr=[sum(y[i]*y[(i+a)%m] for i in range(m)) for a in range(m)]
        S=defaultdict(list)
        for u in range(M):
            a=s*u-F[u]
            S[a%M].append((u,-(a//M)))
        table=[signed_table(h,s+c*M) for c in range(m)]
        for v,U in S.items():
            pred=len(U)*corr[0]
            off=sum(corr[(d2-d1)%m] for u1,d1 in U for u2,d2 in U
                    if u1!=u2 and (u1-u2)%m==0)
            actual=sum(sum(B[v+w*M]**2 for w in range(m)) for B in table)
            assert m*(pred+off)==actual
            D+=abs(off)
            tests['conditional cells']+=1
    return D/(m*M*M)

def discrepancy(Z,M):
    n=len(Z)
    L=[i/n-x/M for i,x in enumerate(sorted(Z))]
    return max(L)-min(L)+1/n

def actual(h):
    n=1<<h
    W=words(h)
    for t in range(n,2*n):
        s=t+h
        H=defaultdict(list)
        for x in range(n):
            H[(W[x]-s*x)%n].append(x)
        R=defaultdict(list)
        for r in range(t):
            z=r
            x=0
            for i in range(t+1,s+1):
                b,z=divmod(2*z,i)
                x=2*x+b
            assert (r*2<t+1)==(x<n//2)
            R[z].append((r,x))
            tests['real points']+=1
        bad=0
        for z in range(s):
            X=H[z%n]
            Y=R[z]
            assert all(x in X for r,x in Y)
            if len(X)!=len(Y):
                bad+=1
                continue
            if not X:continue
            A=discrepancy(X,n)
            B=discrepancy([r for r,x in Y],t)
            assert abs(A-B)<=2/n+6/t+1e-9
            tests['real full cells']+=1
        assert bad<=2*h
        tests['bad endpoints']+=bad

if __name__=='__main__':
    for h in range(1,10):
        actual(h)
        for b in range(1,h//2+1):
            err=conditional(h,b)
            if h==9:print('conditional L1',h,b,err)
    for h in range(1,13):
        group_stats(h)
    print(dict(tests),'ok')
