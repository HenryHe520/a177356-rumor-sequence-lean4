"""Low branch counts and two-line survival, both choices of the overlap."""
import numpy as np
from collections import Counter
from math import log

def children(i,v,e,k):
    a=2*v+e
    return tuple(u for u in (a,a-i) if 0<=u<i+k)

def exact(k,m=24,cap=8):
    A=Counter({((v,),1):1 for v in range(k)})
    snap=0
    for i in range(1,m+1):
        B=Counter()
        for (state,divisor),r in A.items():
            for e in [0,1]:
                row=tuple(sorted(z for x in state for z in children(i,x,e,k)))
                if len(row)>cap:continue
                if row[0]==row[-1]:
                    assert len(row)%divisor==0
                    d=len(row)
                else:d=divisor
                assert len(row)%d==0 and all(x%d==0 for x in Counter(row).values())
                B[row,d]+=r
                snap+=1
        A=B
    C=Counter()
    for (a,d),r in A.items(): C[len(a)]+=r
    print('exact',k,m,'transitions',snap,'counts',sorted(C.items()),flush=True)
    return C[1],C[2]

def pairs(k,m,check=None):
    # At i, keep Q(single), A(two lines both unsplit), S(exactly two).
    G=np.ones(m+k)
    A=np.ones((m+k,m+k))
    S=np.zeros(m+k)
    proxy=0
    for i in range(m,0,-1):
        proxy+=0.5*k*(m/i)**(k/2)*A[0,i]/i
        n=i+k-1
        B=np.zeros((n,n))
        U=np.zeros(n)
        V=np.zeros(n)
        for e in (0,1):
            x=2*np.arange(n)+e
            y=np.where(x>=i,x-i,x)
            both=(x>=i)&(x<i+k)
            J=np.where(both,0.0,0.5)
            U+=J*G[y]
            V+=J*S[y]
            V[both]+=0.5*A[y[both],y[both]+i]
            J=np.where(both,0.0,1.0)
            B+=0.5*(J[:,None]*J)*A[np.ix_(y,y)]
        G,A,S=U,B,V
        assert np.allclose(np.diag(A),G,rtol=0,atol=1e-13)
    if check is not None:
        assert abs(G.sum()*(1<<m)-check[0])<0.001
        assert abs(S.sum()*(1<<m)-check[1])<0.001
    print('k m m^alpha*P(H=1) P(H=2)/P(H=1) finite-proxy normalized',
          k,m,*(round(x,7) for x in (m**(k/2)*G.mean(),S.mean()/G.mean(),
                                    proxy,proxy/log(m))),flush=True)

if __name__=='__main__':
    for k in (1,2):
        pairs(k,24,exact(k))
        for m in [32,64,128,256,384]:
            pairs(k,m)
    print('OK')
