"""Independent checks for arbitrary fixed initial labels and the first-meeting expansion."""
from collections import defaultdict
import numpy as np


def direct(t,h):
    paths={}
    for r in range(1,t+1):
        x=r
        word=0
        for j in range(1,h+1):
            b,x=divmod(2*x,t+j)
            word=2*word+b
            paths[(r,j)]=(word,x)
    return paths


def exact(lo=24,hi=81,h=6):
    nsettings=0
    ncoll=0
    tab=defaultdict(set)
    for t in range(lo,hi):
        paths=direct(t,h)
        a=[0]+[int((r*r+7*r+2)%17<5) for r in range(1,t+1)]
        centered=[t*x-sum(a) for x in a]
        total=sum(x*x for x in centered[1:])
        for r in range(1,t+1):
            for s in range(r+1,t+1):
                j=next((m for m in range(1,h+1) if paths[(r,m)][1]==paths[(s,m)][1]),0)
                if j==0:
                    continue
                x,z=paths[(r,j)]
                y=paths[(s,j)][0]
                assert (x-y)%2
                if 1<=z<=t+j-(1<<j):
                    tab[t,j].add((x,y,r,s,z))
                total+=2*centered[r]*centered[s]
        c=defaultdict(int)
        for r in range(1,t+1):
            c[paths[(r,h)][1]]+=centered[r]
        assert total==sum(v*v for v in c.values())
    for j in range(1,h+1):
        Q=1<<j
        W=[sum((j-i)*(x&(1<<i)) for i in range(j)) for x in range(Q)]
        alt=defaultdict(set)
        for x in range(Q):
            for y in range(1-x%2,Q,2):
                t0=(W[y]-W[x])*pow(x-y,-1,Q)%Q
                z0=(-t0*x-W[x])%Q
                A=(t0*x+W[x]+z0)//Q
                B=(t0*y+W[y]+z0)//Q
                for m in range(hi//Q+1):
                    t=t0+m*Q
                    if lo<=t<hi:
                        for n in range(int(z0==0),(t+j-Q-z0)//Q+1):
                            r,s,z=A+x*m+n,B+y*m+n,z0+n*Q
                            if r<s:
                                alt[t].add((x,y,r,s,z))
        for t in range(lo,hi):
            assert tab[t,j]==alt[t]
            nsettings+=1
            ncoll+=len(alt[t])
    print("integer diagonal and first-meeting identities",hi-lo)
    print("interior word vs start-pair enumeration",nsettings,"tables",ncoll,"unordered pairs")


def check_kernel(N=128,h=6):
    # Sum of centered squared totals over all terminal fibers, divided by N.
    # Each matrix row is constructed by push-forward and pull-back.
    # A list may be chosen *after* seeing these matrices, but is used across t.
    m=2*N
    S=np.zeros((m,m),dtype=np.float64)
    largest=[]
    bins=[]
    mats=[]
    uncentered=[]
    F=[np.arange(1,t+1) for t in range(N,2*N)]
    for j in range(h+1):
        S.fill(0)
        for idx,t in enumerate(range(N,2*N)):
            if j:
                F[idx]=2*F[idx]%(t+j)
            z=F[idx]
            counts=np.bincount(z)
            row=counts[z].astype(float)/t
            S[:t,:t]+=((z[:,None]==z[None,:])-row[:,None]-row[None,:]+row.mean())/N
        assert abs(S.sum(axis=1)).max()<1e-9
        mats.append(S.copy())
        w,V=np.linalg.eigh(S)
        assert w.min()>-1e-10
        largest.append(w[-1])
        uncentered.append(sum(np.bincount(z).astype(float)@np.bincount(z).astype(float) for z in F)/N**2)
        top=V[:,-1]
        r=np.arange(1,m+1)
        binlist=[r%2, (r*r+7*r+2)%17<5, np.mod(np.sin(r)*r,1)<.33, top>0]
        mask=np.asarray(top>0,dtype=float)
        for _ in range(15):
            mask=np.asarray(S@mask>0,dtype=float)
        binlist.append(mask)
        bins.append([float(np.dot(a,S@a)/N) for a in binlist])
    print("N",N,"h",h,"raw pairs/N^2",np.round(uncentered,5))
    print("largest eigenvalue, centered kernel/N",np.round(largest,5))
    print("masks at h",np.round(bins[-1],5))
    print("abs first-meeting sum for final selected mask",
          round(sum(abs(mask@(b-a)@mask)/N for a,b in zip(mats,mats[1:])),6))
    delta=0
    for idx,t in enumerate(range(N,2*N)):
        z=F[idx]
        a=mask[:t]
        diff=np.bincount(z,weights=a-a.mean())
        delta+=sum(abs(diff))/t/N
    print("TV for final selected mask",round(delta,6))


if __name__=="__main__":
    exact()
    check_kernel(96,8)
    check_kernel(256,11)
