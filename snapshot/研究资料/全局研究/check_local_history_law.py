"""Checks for local history projection and the two parity classes of noise blocks."""
import numpy as np
from check_quenched_fourth import Fvals, P


def Z(s,l):
    n=1<<l
    a=Fvals(s,l)%n
    return np.stack([np.bincount(a[e::2],minlength=n) for e in (1,0)])[np.arange(n)%2,a]


def projection(rng):
    num = four = 0
    for b in range(2,6):
        n = 1<<b
        for s0 in range(n):
            w=rng.integers(1,14,size=(n,n))
            # w[u,z] is the raw weight of the word u+n*z
            weights=w.T.reshape(-1)
            f=Fvals(s0,b)
            v1,v2=np.where(((f[:,None]-f)%n==0)&((np.arange(n)[:,None]^np.arange(n))%2!=0))
            shift=(f[v1]-f[v2])//n
            pp=P(s0-b,b)>0
            f1=Fvals(s0-b,b)
            for t in range(n):
                s=s0+t*n
                loc=(f1[None,:]+shift[:,None]+t*(v1-v2)[:,None])%n
                exact=Z(s,2*b)
                prob=(exact>0)@weights
                union=(w[v1]*pp[loc]).sum()
                assert prob<=union
                for d in (1,b//2,b-1):
                    m=n>>d
                    projected=pp.reshape(1<<d,m).sum(axis=0)
                    tot=(w[v1]*projected[loc%m]).sum()
                    big=2*b-d
                    mass=Z(s,big)[np.arange(n*n)%(1<<big)]@weights
                    cover=(P(s-big,d)>0).sum()*mass
                    assert tot<=cover
                    rem=abs((union<<d)-tot)
                    assert (prob<<d)<=cover+rem
                    num+=1
                if s0%4==0:
                    # Independent low and high components after exposing shared randomness.
                    a=rng.integers(1,20,size=n)
                    c=rng.integers(1,20,size=n)
                    a,c=a/a.sum(),c/c.sum()
                    freq=np.arange(1,n,2)/n
                    B=np.exp(2j*np.pi*freq[:,None]*(shift+t*(v1-v2)))@a[v1]
                    T=np.exp(2j*np.pi*freq[:,None]*f1)
                    z1=Z(s,2*b)-np.tile(Z(s,2*b-1),2)
                    assert abs(z1@np.outer(c,a).reshape(-1)-np.sum(B*(T@c)*T.mean(axis=1).conj()))<1.e-9
                    four+=1
    print('conditional projections',num,'weighted Fourier',four)


def parity(rng):
    # Four cells on a ring with two-variable exclusions. tau=1/144.
    n=24
    total=blocked=crucial=0
    for rnd in range(30):
        taboo=np.zeros((4,n,n),dtype=bool)
        for j in range(4):
            idx=rng.integers(n)
            if j%2:
                taboo[j,rng.choice(n,3,replace=False),idx]=True
            else:
                taboo[j,idx,rng.choice(n,3,replace=False)]=True
            taboo[j,*rng.integers(n,size=2)]=True
        assert (taboo.sum(axis=(1,2))*144<=n*n).all()
        ok=np.stack([(taboo[i].sum(axis=1)<=2)&(taboo[(i-1)%4].sum(axis=0)<=2) for i in (0,2)])
        assert np.all(ok.sum(axis=1)*6>=5*n)
        prob=np.zeros((n,n,n,n))
        for i in np.where(ok[0])[0]:
            for j in np.where(ok[1])[0]:
                b1=~(taboo[0,i,:]|taboo[1,:,j])
                b3=~(taboo[2,j,:]|taboo[3,:,i])
                assert min(sum(b1),sum(b3))*6>=5*n
                prob[i,:,j,:]=np.outer(b1/b1.sum(),b3/b3.sum())/np.prod(ok.sum(axis=1))
        assert abs(prob.sum()-1)<1.e-12
        for choose in range(1,16):
            skipped=tuple(k for k in range(4) if not choose&(1<<k))
            m=4-len(skipped)
            marginal=prob.sum(axis=skipped)
            assert marginal.max()*n**m <= (6/5)**m+1.e-10
            total+=1
        for i in range(4):
            p=prob.transpose((i,(i+1)%4,(i+2)%4,(i+3)%4)).sum(axis=(2,3))
            assert not np.any(p[taboo[i]])
            blocked+=taboo[i].sum()
        crucial+=int((~ok).sum())
    print('marginal checks',total,'discarded even symbols',crucial,'forbidden pairs',blocked)
if __name__=='__main__':
    rng=np.random.default_rng(2130)
    projection(rng)
    parity(rng)
