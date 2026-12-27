"""Check the paired upper bound, reduced phase, and sharp interval coefficients."""
from itertools import product
from random import Random
import numpy as np
from check_fractional_returns import F,rate,decimal


def W(n):
    return sum(i*(n&(1<<i)) for i in range(n.bit_length()))


def pairs():
    cases=0
    options=((0,0,4),(1,0,1),(-1,0,1),(0,1,1),(0,-1,1))
    rng=np.random.default_rng(172435)
    for g in range(1,9):
        N=1<<g
        v=np.arange(N)
        w=np.array([W(int(i)) for i in v])
        pairs=list(product(options,repeat=g//2))
        mat=np.array([[t for pair in d for t in pair[:2]]+[0]*(g%2) for d in pairs],dtype=np.int64)
        weights=np.array([np.prod([entry[2]/8 for entry in d]) for d in pairs])
        assert weights.sum()==1
        A=mat@(1<<np.arange(g))
        B=mat@(np.arange(g)<<np.arange(g))
        for j in range(g+1):
            sel=(A%(1<<j)==0)
            assert np.all(B[sel]%(1<<j)==0)
            assert np.all(mat[sel,:j]==0)
            assert weights[sel].sum()<=2**(-(j//2))
        for b in range(1,min(16,N),2):
            phi=np.zeros(N)
            for s in range(g):
                q=1<<(g-s)
                x=np.abs(np.fft.ifft(np.exp((2j*np.pi/q)*((b*w[:q])%q))))
                assert abs(np.mean(x**2)-1/q)<1e-14
            for d in range(min(5,N)):
                sh=rng.random(g)
                i=np.arange(g)
                u=sh[None,:]+((b*w[:,None]+(d+b*i)*v[:,None])%(1<<(g-i)))/(1<<(g-i))
                val=np.abs(np.cos(np.pi*u)).prod(axis=1).mean()
                maj=(.5+.25*(np.cos(2*np.pi*u[:,:2*(g//2):2])+np.cos(2*np.pi*u[:,1::2]))).prod(axis=1).mean()
                fc=np.exp(2j*np.pi*((b*A[:,None]*w+(d*A[:,None]+b*B[:,None])*v)%N)/N).mean(axis=1)
                expected=weights@(np.exp(2j*np.pi*(mat@sh))*fc)
                assert abs(expected-maj)<1e-12 and val<=maj+1e-12 and maj<=weights@np.abs(fc)+1e-12
                cases+=1
    print("paired products",cases,flush=True)


def phase():
    rnd=Random(182428)
    checks=0
    allfreq=0
    for _ in range(30000):
        l=rnd.randint(5,95)
        b=rnd.randint(1,(l-1)//2)
        A,r=(rnd.randrange(-10**10,10**10) for _ in range(2))
        h0=l+b
        nu=rnd.randrange(b)
        h=h0-nu
        k=rnd.randrange(1,1<<h,2)
        a,d=(h+1)//2,h//2
        g=min(b-nu,d-b)
        assert b+g<=a and l-a>=d-b
        if g==0:continue
        x=rnd.randrange(1<<l)
        x^=1-((x+A)&1)
        y=x%(1<<a)
        u=x%(1<<b)
        v=y>>b
        X=x>>a
        mod=1<<h
        def S(z):return (W(z)-r)*pow(z+A,-1,mod)%mod
        assert (S(x)-S(y)-(1<<a)*pow(y+A,-1,mod)*(W(X)+(a-S(y))*X))%mod==0
        j=rnd.randint(1,g)
        i=b+j
        def C(z):return k*pow(z+A,-1,mod)*(S(z)+i-h)
        beta=k*pow(u+A,-2,1<<g)%(1<<g)
        D=beta*(h-g-2*S(u))
        assert (C(y)-C(u)-(1<<b)*(beta*W(v)+(D+(g-j)*beta)*v))%(1<<i)==0
        checks+=1
    print("reduced character identities",checks,flush=True)
    for l in range(3,9):
        for b in range(1,(l+1)//2):
            h=l+b
            N=1<<h
            e=np.arange(N)
            x=e%(1<<l)
            z=e>>l
            for j1,j2 in [(0,1<<l),(0,1),(1,1<<(l-1)),(6,8)]:
                for freq in range(1<<b):
                    p=((j1<=x)&(x<j2))*np.exp((2j*np.pi/(1<<b))*freq*z)
                    f=np.fft.fft(p)/N
                    assert np.all(abs(f[(e-freq)%(1<<b)!=0])<1e-12)
                    assert abs(f[0]-((j2-j1)/(1<<l) if freq==0 else 0))<1e-12
                    assert np.all(abs(f[1:])<=np.minimum(1,(1<<b)/(2*np.minimum(e[1:],N-e[1:])))+1e-12)
                    allfreq+=len(f)
    print("interval coefficients",allfreq,flush=True)


if __name__=="__main__":
    pairs()
    phase()
    for lam,z in [(1,162805),(2,179813),(3,186226),(5,191627),(7,194005),(9,195339)]:
        a,b=rate(lam,5,F(1,3))
        assert F(z-1,10**6)<a<=b<F(z,10**6)
        print("rate",lam,decimal(a),z)
