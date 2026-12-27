"""All comparisons below are exact. Finite grid optima are not the real maximum."""
from fractions import Fraction as F
from functools import lru_cache
from random import Random
from check_information import w


@lru_cache(maxsize=65536)
def scaled_C(h,p):
    # 4^h C(p/2^h), computed from the defining series.
    c=2*p*(1<<h)
    for a in range(1,h+1):
        t=p% (1<<a)
        c-=t*((1<<a)-t)
    return c


def value(m,r,h,p):
    return 2*r*p*(1<<h)-m*p*p-scaled_C(h,p)


def brute(m,r,h):
    return max(value(m,r,h,p) for p in range((1<<h)+1))


def max_grid(m,r,h):
    a=0
    for j in range(h):
        b=2*r>=m+2
        a=4*a+b*(4*r-m-3)
        m+=1
        r=2*r-m*b
    return a+max(0,2*r-m-2)


def grid_checks():
    runs=steps=terminal=0
    for t in range(1,32):
        for start in range(1,t+2):
            m,r,p=t,start,0
            for h in range(10):
                g=brute(t,start,h)
                assert g==max_grid(t,start,h)==max(value(t,start,h,p),value(t,start,h,p+1))
                upper=value(t,start,h,p+1)
                later=brute(t,start,h+3)
                assert later-64*g==brute(m,min(r,m+2-r),3)
                assert later-64*upper==brute(m,m+2-r,3)
                if 2*r==m+1:
                    assert r>0
                    terminal+=1
                b=2*r>=m+2
                p=2*p+b
                r=2*r-(m+1)*b
                m+=1
                assert 1<=r<=m+1
                steps+=1
            runs+=1
    print('grid runs',runs,'levels',steps,'oriented zero edges',terminal)


def rho(k,a):
    return F(sum(j*((a>>(k-j))&1)*(1<<(k-j)) for j in range(1,k+1)),1<<k)


def form(t):
    a,b,c=t
    return b*b-a*c


def sub(p,q):
    return tuple(a-b for a,b in zip(p,q))


def cross(u,v):
    a,b,c=u
    d,e,f=v
    return b*f-c*e,c*d-a*f,a*e-b*d


def coordinates(R,count):
    for _ in range(count):
        k=R.randrange(1,20)
        l=R.randrange(1,14)
        L=R.randrange(3,40)
        N=L<<k
        m=R.randrange(N,2*N)
        a=R.randrange(1<<k)
        u=R.randrange(1<<l)
        i=(a<<l)+u
        x=F(i,1<<(k+l))
        p=F(a,1<<k)
        X=F(u,1<<l)
        y=L*X
        rho0=rho(k,a)
        assert rho0==F(k*a-w(a),1<<k)
        rho1=rho(k+l,i)
        C0=F(scaled_C(k,a),4**k)
        C1=F(scaled_C(k+l,i),4**(k+l))
        e=rho(l,u)/2**k
        assert rho1==rho0+k*X/2**k+e
        r=m*x+rho1
        s=2*r*x-m*x*x-C1
        A,B,C=F(m+k,N),r-m*p-rho0,N*(s-2*p*r+p*p*m+C0)
        assert B==A*y+e
        assert C==A*y*y+2*e*y-F(L*L,N)*F(scaled_C(l,u),4**l)
        def shift(z):
            t,r,s=z
            return F(t,N),r-x*t,N*(s-2*x*r+x*x*t)
        Q=R.randint(1,37)
        def delta():
            return R.randint(-20,20),R.randint(-50,50),F(R.randint(-35,35),Q)
        d,f=delta(),delta()
        assert form(d)==form(shift(d))
        assert form(sub(d,f))==form(sub(shift(d),shift(f)))
        j,h,g=[Q*z for z in cross(d,f)]
        assert all(F(z).denominator==1 for z in [j,h,g])
        J,H,G=[Q*z for z in cross(shift(d),shift(f))]
        assert J==N*(j+h*x+g*x*x) and H==h+2*g*x and G==F(g,N)
        assert H*H-4*J*G==h*h-4*j*g
    print('cone and lattice identities',count)


def slopes(R,count):
    for _ in range(count):
        i=R.randint(1,100)
        j=i+R.randint(1,50)
        h=R.randint(2,9)
        a=R.randint(1,i+1)
        b=R.randint(1,j+1)
        def opt(m,r):
            return max((value(m,r,h,p),p) for p in range(2**h+1))
        v,x=opt(i,a)
        u,y=opt(j,b)
        d=j-i
        D=(b-a)**2*4**h-d*(u-v)
        assert ((b-a)*2**h-d*y)**2<=D<=((b-a)*2**h-d*x)**2
    print('grid comparisons of the two slopes',count)


if __name__=='__main__':
    rnd=Random(177356)
    grid_checks()
    coordinates(rnd,2500)
    slopes(rnd,2500)
    print('OK')
