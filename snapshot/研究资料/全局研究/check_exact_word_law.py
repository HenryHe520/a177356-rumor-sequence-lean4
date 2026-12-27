"""Check exact-word counts, rank tails and finite cumulants."""
import ctypes as ct
import numpy as np
from route import compile_local
from check_real_moment import count_p

U = ct.c_uint64

def draw(lib, trials, jmax, exhaustive=False):
    assert 0 <= jmax <= 20
    f=lib.draw
    f.argtypes=[ct.c_int,ct.c_int,U,ct.c_int,ct.POINTER(U)]
    f.restype=ct.c_int
    out=np.zeros((trials,jmax+1,4),dtype=np.uint64)
    status=f(trials,jmax,1773560136,int(exhaustive),out.ctypes.data_as(ct.POINTER(U)))
    assert status==0, status
    return out

def verify(lib):
    out=draw(lib,65536,4,True)
    F=np.zeros(65536,np.int64)
    for m in range(1,17):
        F=2*F+m*((np.arange(65536)>>(m-1))&1)
        if m&(m-1): continue
        p,h=count_p(m,False)
        eq,hh,size,r=out[:,m.bit_length()-1].astype(np.int64).T
        pref=np.cumsum(np.r_[0,p>0])
        assert np.all(p[F]==eq)
        assert np.all(h[F+r]==hh)
        assert np.all(size==pref[np.minimum(F+m+2,len(p))]-pref[np.maximum(0,F-m-1)])
    print('exhaustive m=16 words',len(out),'three checks per dyadic layer',5)
    for m in (6,12,18):
        p,h=count_p(m,False)
        # Sum of sorted ranks in the sliding window. Evaluate in blocks.
        W=np.lib.stride_tricks.sliding_window_view(np.pad(p,m+1),m+2)
        assert np.array_equal(W.sum(1),h)
        mass=p[p>0].astype(float)
        for q in (.99,1.,1.5,2.):
            lnp,lnh=np.log(mass),np.log(h)
            a,b=mass**q,h.astype(float)**q
            Z=(m+2)*a.sum()/b.sum()
            c=np.zeros(m+2)
            for i in range(0,len(W),8192):
                X=np.sort(W[i:i+8192],axis=1)[:,::-1].astype(float)
                c+=(X**q).sum(0)
            assert abs(c.sum()/b.sum()-Z)<1e-10
            u,v=np.average(lnp,weights=a),np.average(lnh,weights=b)
            va,vb=np.average((lnp-u)**2,weights=a),np.average((lnh-v)**2,weights=b)
            print('m q ratio aP aH vP vH beyond rank 4',m,q,*(round(t,7) for t in
                  (Z,u,v,va,vb,c[4:].sum()/c.sum())))

def sample(lib, trials, jmax):
    data=draw(lib,trials,jmax)
    print('fixed-seed sample under the fair word law and size-biased cells',trials)
    print('m mean ln p/H (separate) variance ln p/H (separate) mean gap p99 gap mean/max support')
    for j in range(3,jmax+1):
        p,h,size,_=data[:,j,:].T
        x,y=np.log(p),np.log(h)
        print(1<<j,*(round(u,6) for u in
            (x.mean(),y.mean(),x.var(),y.var(),(y-x).mean(),np.quantile(y-x,.99),size.mean())),size.max())

if __name__=='__main__':
    with compile_local('exact_word_law') as lib:
        verify(lib)
        sample(lib,4096,15)
