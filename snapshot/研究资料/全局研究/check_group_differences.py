"""Integer high-bit identities and exact rational return constants.
FFT comparisons check the group average only numerically."""
import numpy as np
from check_fractional_returns import rate,decimal,F


def W(p):
    return sum((p & (1<<i))*i for i in range(p.bit_length()))


def identities():
    from functools import lru_cache
    weight = lru_cache(maxsize=None)(W)
    tests = steps = 0
    for j in range(3,10):
        N = 1<<j
        h = j//2
        a = j-h
        x = np.arange(N,dtype=np.int64)
        w = np.array([W(i) for i in range(N)])
        y = (x[:,None]-x)%N
        v,u = np.nonzero(y%2)
        d = (v-u)%N
        p,b = v%(1<<a),u%(1<<a)
        A,B = v>>a,u>>a
        inv = np.array([pow(i,-1,N) if i%2 else 0 for i in range(N)])
        H = inv[(p-b)%N]
        slope = ((w[v]-w[u])*inv[d])%N
        s = ((w[p]-w[b])*H)%N
        assert not np.any((slope-s-(1<<a)*H*(w[A]-w[B]+(a-s)*(A-B)))%N)
        assert not np.any((d*H-1-(1<<a)*H*(A-B))%N)
        tests+=len(v)
    for j in range(4,25):
        for i in range(4,min(j//2,10)+1):
            n=1<<i
            t=i-2
            for p in range(1<<t):
                for b in range(1-(p&1),1<<t,2):
                    d=(p-b)%n
                    inv=pow(d,-1,n)
                    s=((weight(p)-weight(b))*inv)%n
                    for c,z in ((j-1,1),(j+3,5)):
                        B=(c+z*(j-i-s))*inv%n
                        for P,Q in ((1,0),(0,1),(1,1),(2,0),(0,2)):
                            a,e = p+(P<<t),b+(Q<<t)
                            u=pow(a-e,-1,n)
                            v=(weight(a)-weight(e))*u%n
                            b1=(c+z*(j-i-v))*u%n
                            pos = t + (max(P,Q)==2)
                            assert (b1-B+((P-Q)<<t)*(c+z*(j-i+pos-2*s))*inv*inv)%n==0
                            assert ((c+z*(j-i+1-v))*u-(c+z*(j-i+1-s))*inv)%(n//2)==0
                            steps+=1
    print("high pairs",tests,"digit perturbations",steps,flush=True)


def fourier(g):
    n=1<<g
    p=np.arange(n)
    w=np.array([W(int(i)) for i in p])
    odd=np.array([pow(5,i,n)*sgn%n for sgn in [1,-1] for i in range(n//4)])
    inv=np.array([pow(int(i),-1,n) for i in odd])
    assert len(set(odd))==n//2
    delta=((w[(p+odd[:,None])%n]-w)*inv[:,None])%n
    A=np.zeros((n//2,n))
    for i,row in enumerate(delta):
        A[i]=np.bincount(row,minlength=n)
    shape=(2,n//4,n)
    A=A.reshape(shape)/A.sum()
    phi=np.ones((n//2,n))
    for j in range(g):
        phi*=np.abs(np.cos(np.pi*((odd[:,None]*(p+j))%(n>>j))/(n>>j)))
    phi=phi.reshape(shape)
    assert abs(np.mean(phi**2)-1/n)<1e-12
    C=np.fft.fftn(A)
    prod=np.fft.ifftn(C.conj()*np.fft.fftn(phi)).real
    assert abs(prod.mean()-phi.mean())<1e-12
    ang=np.arange(n)
    for i in [0,n//2-1]:
        for t in (0,7,13):
            arg=(odd[i]*(w[None,:]+((t+ang[:,None])%n)*p))%n
            # Compare with the defining cosine sum for all small groups.
            if g<=6:
                res=0
                for u,d in enumerate(odd):
                    r=np.exp(2j*np.pi*((d*arg)%n)/n).mean(axis=1)
                    res+=np.abs(r[delta[u]]).mean()
                assert abs(prod.reshape(n//2,n)[i,t]-res/(n//2)) < 1e-12
    high=max(np.abs(C[:,:,1::2]).max(),np.abs(C[:,1::2,:]).max())
    assert high<=.75**max(0,g//2-3)+1e-12
    print("g, primitive max, first mean, group RMS",g,round(high,9),
          round(phi.mean(),9),round(np.mean(prod**2)**.5,9),flush=True)


if __name__=="__main__":
    identities()
    for j in range(4,11):
        fourier(j)
    for lam,z in [(1,163728),(2,180260),(3,186496),(5,191762),(7,194089),(9,195397)]:
        a,b=rate(lam,5,F(323,1323))
        assert F(z-1,10**6)<a<=b<F(z,10**6)
        print("rate",lam,decimal(a),z)
