"""Exact tests of interior steps, directed rounding and finite entropy bookkeeping."""
from collections import Counter
from math import log2, fsum

from check_information import count


def entropy(xs):
    c=Counter(xs)
    return log2(c.total())-fsum(x*log2(x) for x in c.values())/c.total()


def cond(xs,ys):
    return entropy(zip(xs,ys))-entropy(ys)


def binary(p):
    if not 0<p<1:
        return 0
    return -p*log2(p)-(1-p)*log2(1-p)


def interior(stop=512):
    states=edges=0
    for m in range(4,stop+1):
        n=m+1
        for x in range(1,m+2):
            children=[2*x-n*b for b in (0,1) if 0<=2*x-n*b<=n+2]
            inside=[y for y in children if 0<y<n+2]
            d=min(x,m+2-x)
            f=min(2*d,n+2-2*d)
            assert len(children)==1+(n<=2*x<=n+2)
            assert len(inside)==1+(f==1)
            assert (len(children)!=len(inside))==(f==2 and d!=1)
            for y in inside:
                assert min(y,n+2-y)==f
                assert y>=n or y==2*x%n
                edges+=1
            states+=1
    print('interior states',states,'interior edges',edges)


def sync(limit=129):
    singles=pairs=0
    def nearest(m,d,u):
        v=(m+2)*u
        e=v%d
        if (e and 2*e<d and 2*u>d) or (2*e>d and 2*u<d):
            return (v+d//2)//d
        return None
    for d in range(3,limit+1,2):
        for m in range(4,d+4):
            for u in range(1,d):
                x=nearest(m,d,u)
                if x is None: continue
                singles+=1
                assert min(x,m+2-x)==((m+2)*min(u,d-u)+d-1)//d
                y=nearest(m+1,d,2*u%d)
                if y is None: continue
                assert y==2*x-(m+1)*(2*u>d)
                pairs+=1
    print('rounding states',singles,'consecutive valid pairs',pairs)


def accounting(N=2**14):
    t=12230
    z={t:2}
    b={}
    for i in range(t+1,2*N+41):
        b[i],z[i]=divmod(2*z[i-1],i)
        assert 0<z[i]<i
    ind=range(N,2*N)
    ntests=0
    maxerr=0
    for ell in [1,3,6,8]:
        c=[sum(b[i+j]<<(ell-j) for j in range(1,ell+1)) for i in ind]
        y=[(z[i]<<ell)//i for i in ind]
        first=[b[i+1] for i in ind]
        last=[b[i+ell] for i in ind]
        suffix=[w%(1<<(ell-1)) for w in c]
        misses=0
        marks=Counter()
        J=N.bit_length()-1-ell-4
        for i,C,Y in zip(ind,c,y):
            if C!=Y:
                assert C<Y<(1<<ell)
                zero=max(a for a in range(i+1,i+ell+1) if not b[a])
                assert all(b[a] for a in range(zero+1,zero+J+1))
                marks[zero]+=1
                misses+=1
        assert max(marks.values(),default=0)<=ell
        assert misses*(J+1)<=ell*(J+1+N+ell)
        print('ell',ell,'mismatch',misses,'of',N)
        for k in range(9):
            for q in [1,3,5]:
                B=q<<k
                A=B*(2 if q!=3 else 1)
                p=[(i%A,z[i]%B,C>>1) for i,C in zip(ind,c)]
                p1=[((i+1)%A,z[i+1]%B,w) for i,w in zip(ind,suffix)]
                F=cond(last,p)
                R=cond(first,p1)
                delta=entropy(p1)-entropy(p)
                assert abs(delta)<=binary(1/N)+1e-10
                D=0
                if k:
                    half=B//2
                    digit=[z[i]%B//half for i in ind]
                    lo=[(i%A,z[i]%half) for i in ind]
                    D=cond(digit,list(zip(lo,c)))
                    Dy=cond(digit,list(zip(lo,y)))
                    assert abs(Dy-D)<=binary(misses/N)+misses/N+1e-10
                    bound=(fsum(log2(count(k,i+1,z[i+1])) for i in ind)+
                           sum(log2(count(j,2*N,z[2*N]))-log2(count(j,N,z[N]))
                               for j in range(1,k)))/(k*N)
                    assert R<=bound+1e-10
                err=abs(F-R-D-delta)
                maxerr=max(maxerr,err)
                assert err<1e-10
                if q==1 and ell==3:
                    print('B',B,'F %.6f R %.6f digit %.6f boundary %+.6f'%(F,R,D,delta))
                ntests+=1
    print('entropy identities',ntests,'max abs residual',maxerr)


if __name__=='__main__':
    interior()
    sync()
    accounting()
