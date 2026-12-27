"""First meetings, sign changes, and the two-dimensional Fourier estimate."""
from collections import Counter,defaultdict
from math import comb,pi,log2
from random import Random
import cmath
import numpy as np

def e(t):
    return cmath.exp((2j*pi)*t)


def words(h):
    return [sum(k<<k for k in range(h) if (x>>k)&1) for x in range(1<<h)]


def record(x,y,h,inherited=0):
    last=inherited
    change=diff=0
    for j in range(h):
        d=((x>>j)&1)-((y>>j)&1)
        if d:
            diff+=1
            change+=bool(last and last!=d)
            last=d
    return change,diff,last


def pair_tables(maxh=10):
    prev=None
    tables={}
    for h in range(1,maxh+1):
        m=1<<h
        w=words(h)
        tables[h]=A=[Counter() for _ in range(m)]
        inv=[pow(d,-1,m) if d%2 else 0 for d in range(m)]
        for x in range(1,m,2):
            for y in range(0,m,2):
                s=((w[x]-w[y])*inv[(x-y)%m])%m
                j,k,_=record(x,y,h)
                A[s][j,k-1]+=2
        agg=sum(A,Counter())
        expected=Counter({(j,k):2*comb(h-1,k)*comb(k,j)*(1<<(h-1-k))
                          for k in range(h) for j in range(k+1)})
        assert agg==expected and sum(agg.values())==m*m//2
        inc=deviation=parity=0
        for s,a in enumerate(A):
            n=sum(a.values())
            parity+=abs(sum(v*(-1)**j for (j,k),v in a.items()))
            deviation+=sum(abs(a[p]*(m*m//2)-n*count) for p,count in agg.items())
            if not prev:continue
            b=prev[s%(m//2)]
            target=Counter()
            for (j,k),v in b.items():
                target[j,k]+=2*v
                target[j,k+1]+=v
                target[j+1,k+1]+=v
            assert a+A[s^(m//2)]==target
            inc+=sum(abs(2*a[p]-target[p]) for p in agg)
        print('pair',h,'ordered',sum(agg.values()),'increment L1',inc/(2*m*m),
              'multinomial L1',deviation/(m**4/2),'parity L1',parity/(m*m),flush=True)
        prev=A
    return tables


def real_check(tables):
    nr=cuts=joins=0
    for h in range(1,9):
        m=1<<h
        W=words(h)
        for a in range(1,9):
            t=4*m+2*a-h
            s=t+h
            probs=defaultdict(list)
            actual=Counter()
            for r in range(t):
                z=r
                w=turn=0
                path=[r]
                for i in range(t+1,s+1):
                    d,z=divmod(2*z,i)
                    w=w*2+d
                    path.append(z)
                probs[z].append((w,path))
            for z,items in probs.items():
                for x,p in items:
                    for y,q in items:
                        if p[-2]==q[-2]:continue
                        assert (x-y)&1 and all(i!=j for i,j in zip(p[:-1],q[:-1]))
                        count=sum((p[k]-q[k])*(p[k+1]-q[k+1])<0 for k in range(h-1))
                        j,d,last=record(x,y,h)
                        assert count==j and (p[0]-q[0])*last>0
                        actual[x,y]+=1
                        joins+=1
            target=Counter()
            groups=defaultdict(list)
            for x in range(m):
                groups[(s*x-W[x])%m].append(x)
            for c,chars in groups.items():
                z0=(-c)%m
                for x in chars:
                    for y in chars:
                        if not ((x-y)&1):continue
                        u=max((x^(x+1)).bit_length(),(y^(y+1)).bit_length())-1
                        hi=min(s-1,s+2-3*(1<<u))
                        num=max(0,1+(hi-z0)//m)
                        assert num==actual[x,y] and abs(num-t/m)<=5
                        j,k,_=record(x,y,h)
                        target[j,k-1]+=1
                        cuts+=1
            assert target==tables[h][s%m] and sum(actual.values())==sum(
                1 for v in probs.values() for x,p in v for y,q in v if p[-2]!=q[-2])
            nr+=t
    print('real starts',nr,'word pairs',cuts,'ordered merges',joins,flush=True)


def C(x,z,w):
    a=e(x)
    return np.eye(2)/2**.5+w/2*np.array([[a,z*a.conjugate()],[z*a,a.conjugate()]])


def H(x,y,z):
    a=e(x+y)
    return np.eye(2)+z.real/2*np.array([[0,a.conjugate()],[a,0]])


def children(x,y):
    for i in range(2):
        for j in range(2):
            yield ((x+y+i)/2)%1,(y+j)/2


def odd_fourier(rng):
    errs=[]
    for h in range(1,7):
        m=1<<h
        W=words(h)
        for it in range(24):
            s=rng.randrange(m)
            xi=rng.randrange(1,m,2)
            z=e(rng.random())
            w=e(rng.random())
            P=np.eye(2)
            x0,y0=xi*s/m%1,xi/m
            for i in range(h):
                P=P@C(x0,z,w)
                x0,y0=(2*x0-2*y0)%1,(2*y0)%1
            assert (x0,y0)==(0,0)
            actual=P@np.ones(2)*2**(-h/2)
            for flag in (0,1):
                val=0j
                for x in range(m):
                    for y in range(m):
                        j,k,_=record(x,y,h,1-2*flag)
                        f=xi*(s*(x-y)-W[x]+W[y])
                        val+=z**j*(w*2**.5)**k*e(f%m/m)
                errs.append(abs(val/m**2-actual[flag]))
    assert max(errs)<1e-11
    print('tilted Fourier',len(errs),'error',max(errs),flush=True)

def metric_test(rng):
    err=[]
    ratios=[]
    special=[(1,1),(1,1j),(-1,1j),(1j,1),(1j,(1-1j)/2**.5),
             (1j,(1+1j)/2**.5),(-1j,-1)]
    for it in range(410):
        if it<140:
            z,w=special[it%len(special)]
        else:
            z,w=e(rng.random()),e(rng.random())
        x,y=(0,0) if it<28 else (rng.random(),rng.random())
        v=np.array([e(rng.random()),e(rng.random())*rng.random()])
        if it<28:v=np.array([1,[1,-1,1j,0][it//7]],dtype=complex)
        L=sum(A.conj().T@H(a,b,z)@A/4 for a,b in children(x,y) for A in [C(a,z,w)])
        err.append(np.max(abs(L-H(x,y,z))))
        V=(v.conj()@H(x,y,z)@v).real
        X,Y=np.array([x]),np.array([y])
        a,b=v[0:1],v[1:2]
        for level in range(5):
            X,Y=np.tile(np.r_[X+Y,X+Y+1]/2,2)%1,np.repeat(np.r_[0,1],2*len(Y))/2+np.tile(Y,4)/2
            f=np.exp((2j*pi)*X)
            a,b=np.tile(a,4),np.tile(b,4)
            a,b=(a/2**.5+w/2*(a*f+b*z*f.conj()),
                 b/2**.5+w/2*(a*z*f+b*f.conj()))
        R=(abs(a)**2+abs(b)**2+z.real*(np.exp((2j*pi)*(X+Y))*a*b.conj()).real)/V
        err.append(abs(R.mean()-1))
        ratios.append(np.sqrt(R).mean())
    assert max(err)<1e-11 and max(ratios)<1
    print('metric trees',len(ratios),'error',max(err),'largest sampled ratio',max(ratios))


if __name__=='__main__':
    rng=Random(283)
    real_check(pair_tables())
    odd_fourier(rng)
    metric_test(rng)
