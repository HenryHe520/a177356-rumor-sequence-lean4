"""Integer checks for the layer-dependent square law; no estimated limits."""
import numpy as np
from check_gap_condition import weights
from random import Random

def unique():
    n=0
    stats=[]
    for k in range(2,11):
        m=1<<k
        w=weights(k)
        a=np.arange(m,dtype=np.int64)
        hist=np.zeros(m,dtype=np.int64)
        for d in range(1,m,2):
            x=(a+d)&(m-1)
            wd=(np.take(w,x)-w)&(m-1)
            # Ordered signed differences from the low bits.
            v=a^x
            tmp=np.full(m,-1,dtype=np.int64)
            tmp[wd]=v
            assert np.all(tmp[wd]==v)
            # Only the sign at the top position may vary.
            b=a&v&((m>>1)-1)
            tmp[wd]=b
            assert np.all(tmp[wd]==b)
            counts=np.bincount(wd,minlength=m)
            assert np.all(counts[wd]==(1<<(k-np.array([int(u&((m>>1)-1)).bit_count() for u in v]))))
            s=(wd*pow(d,-1,m))&(m-1)
            hist=np.maximum(hist,np.bincount(s,minlength=m))
            n+=len(a)
        stats.append((k,round(hist.mean()/m,6),int(hist.max())))
    print("signed difference checks",n,"k, mean largest mass, maximal count",stats,flush=True)

def phase(h,g):
    n=1<<h
    N=n<<g
    w=np.array(weights(h))
    x=np.arange(n)
    w0=np.array(weights(g))
    a=np.arange(1<<g)
    U=np.zeros(N,dtype=np.int64)
    D=np.zeros(N,dtype=np.int64)
    for T in range(N):
        v=((T+h)*x-w)&(N-1)
        low=np.bincount(v&(n-1),minlength=n)
        orig=np.bincount(v,minlength=N)
        free=np.ones(N,dtype=bool)
        for y in np.unique((T*a-w0)&((1<<g)-1)):
            free&=np.roll(orig==0,int(y)*n)
        mask=np.tile(low,1<<g)*free
        D[T]=np.count_nonzero(mask)
        U[T]=mask.sum()
    assert np.all(U>=2*D)
    if g==1:
        T=np.arange(N)
        assert not np.any(D[((T%2)==1)|((T%8)==2)])
        if h>=4:
            assert not np.any(D[np.isin(T%32,[4,12,20])])
    return D,U

def phase_checks():
    tables={}
    tests=0
    for g in range(1,5):
        for h in range(2,14-g):
            d,u=phase(h,g)
            tables[h,g]=(d,u)
            n=len(d)
            # Every addend uses the same final layer and the corresponding
            # translated starting phase. Arrays store counts, not densities.
            def part(j,k=0):
                x=tables[h+j,1][k]
                return np.roll(np.tile(x,n//len(x)),j)*(n//len(x))
            assert np.array_equal(d,sum(part(j) for j in range(g)))
            if g==2:assert np.array_equal(u,part(0,1)+part(1,1))
            if h>2:
                last=tables[h-1,g]
                for a,b in zip((d,u),last):
                    assert np.all(a<=2*np.tile(b,2))
            tests+=n
            if g==1 and h in (4,6,8,10,12):
                M=(h+1)**2*u/n
                L=(h+1)**2*d/n
                print("h, fraction positive, normalized death and mass means, rms mass",
                  h,*[round(float(v),6) for v in ((d>0).mean(),L.mean(),M.mean(),np.sqrt(np.mean(M*M)))],flush=True)
    print("phase comparisons",tests,flush=True)

def ref_weights(h,g,prefix,T):
    n=1<<h
    N=n<<g
    a=np.arange(N)
    w=np.array(weights(h+g))
    img=np.bincount(((T+h)*a-w)&(N-1),minlength=N)
    C=[]
    for y in range(1<<g):
        v=((T+h)*a[:n]-w[:n]+(y<<h))&(N-1)
        C.append((img[v]==0).reshape(1<<prefix,-1))
    return np.array(C)

def replicas():
    rng=Random(17735627)
    count=0
    for j in range(300):
        g=rng.randint(1,3)
        h=rng.randint(2,8)
        r=rng.randrange(1,min(5,h))
        k=h+rng.randint(0,2)
        T=rng.randrange(1<<(k+g))
        A=ref_weights(h,g,r,T)
        B=ref_weights(k,g,r,T)
        u,v=A.sum(-1),B.sum(-1)
        lhs=(u*u).sum()*4**(k-h)+(v*v).sum()-2*(u*v).sum()*2**(k-h)
        rhs=((u*2**(k-h)-v)**2).sum()
        assert lhs==rhs
        if h<=5:
            assert (A[:,:,:,None]&B[:,:,None,:]).sum()==(u*v).sum()
        count+=1
    print("shared-prefix replica tests",count)

if __name__=="__main__":
    unique()
    replicas()
    phase_checks()
