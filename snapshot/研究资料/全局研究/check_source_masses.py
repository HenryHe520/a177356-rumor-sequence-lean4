"""Exact finite checks of the support differences and group counts."""
from fractions import Fraction as F
from random import Random
import numpy as np
from check_tilted_tail import W


def validate():
    tested=0
    tot=0
    raw={}
    for h in range(2,13):
        n=1<<h
        x=np.arange(n)
        w=np.array([W(k) for k in range(n)])
        phase=np.zeros(8,dtype=int)
        least=np.full(8,n*2)
        num=mass=base=0
        bylayer=np.zeros(2*n,dtype=int)
        bymass=np.zeros(2*n,dtype=int)
        for T in range(0,n*2):
            s=T+h
            a=np.bincount((s*x-w)%(2*n),minlength=2*n)
            p=a[:n]+a[n:]
            assert not np.any(p%2)
            base+=int(np.count_nonzero(p))
            if T%2:
                full=np.concatenate([p,p])
            else:
                full=2*a
            keep=np.tile(p,2)[full==0]
            keep=keep[keep>0]
            cnt=len(keep)
            sm=int(keep.sum())
            bylayer[T]=cnt
            bymass[T]=sm
            if cnt:
                assert T%2==0 and T%8!=2
                least[T%8]=min(least[T%8],int(keep.min()))
                assert sm>=2*cnt
            if T%8==4 and h>=4:
                assert sm>=4*cnt
            phase[T%8]+=cnt
            num+=cnt
            mass+=sm
            tested+=1
            tot+=2*n
        if h>=3:
            d,u=raw[h-1]
            assert np.all(bylayer<=2*np.tile(d,2))
            assert np.all(bymass<=2*np.tile(u,2))
            assert numprev*2==baseprev*4-base
        raw[h]=(bylayer,bymass)
        baseprev=base
        numprev=num
        least[least==2*n]=0
        print("h",h,"h^2 D, h^2 U, min P by T=0,2,4,6 mod 8",
              round(h*h*num/(4*n*n),7),round(h*h*mass/(4*n*n),7),tuple(map(int,least[::2])))
    print("layer and endpoint tests",tested,tot)


def manydepth():
    cases=0
    rng=Random(177356)
    for i in range(300):
        h=rng.randrange(2,10)
        g=rng.randrange(1,h+1)
        T=rng.randrange(1<<20,1<<21)
        y=[]
        for j in range(h,h+2):
            Q=1<<(j+g)
            x=np.arange(Q)
            w=np.zeros_like(x)
            for k in range(j+g):
                w+=(x&(1<<k))*k
            a=(T+j)*x-w
            p=np.bincount(a%Q,minlength=Q)
            q=np.tile(np.bincount(a[:1<<j]%(1<<j),minlength=1<<j),1<<g)
            E=(q>0)&(p==0)
            y.append((np.count_nonzero(E),q[E].sum()))
            assert len(set((a[:1<<j]%(1<<j)).tolist()))*(1<<g)-np.count_nonzero(p)==y[-1][0]
        assert y[1][0]<=2*y[0][0] and y[1][1]<=2*y[0][1]
        cases+=1
    print("multi-step monotonicity samples",cases)


def algebra():
    for h in range(1,60):
        for g in range(1,h+1):
            B=F(h*g,h+g)
            d=F(g,h+g)
            assert 4*d*d/B==F(4*g,h*(h+g))
            for t in [0,1,2,13,117]:
                assert (1+F(h,4)*(F(4,g)+t/B))**(-2)==d*d/(1+F(t,4))**2
    print("transform and scale identities verified")


if __name__=="__main__":
    validate()
    manydepth()
    algebra()
