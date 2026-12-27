"""Exact algebra and finite-word checks for the direction and list estimates."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import gcd
from sympy import Matrix, symbols, expand, simplify


def algebra():
    A,B,C,D,X,Y = symbols("A B C D X Y")
    a,b,c,d,e = symbols("a b c d e")
    y,u = symbols("y u")
    P = Matrix([y,u])
    H = Matrix([[a,b],[c,-a]])
    U = Matrix([d,e])
    def mons(x,z):
        return [x*x,x*z,z*z,x,z,1]
    linear = Matrix([[A,B],[C,D]])
    R = linear*P+Matrix([X,Y])
    L = Matrix([[expand(p).coeff(y,i).coeff(u,j)
            for i,j in [(2,0),(1,1),(0,2),(1,0),(0,1),(0,0)]]
            for p in mons(*R)])
    assert simplify(L.det()-(A*D-B*C)**4)==0
    change = H*P+U
    diff = (-u*change[0]+y*change[1]).expand()
    assert [diff.coeff(v) for v in [a,b,c,d,e]]==[-2*y*u,-u*u,y*y,-u,y]
    M = Matrix([[1,y],[0,1]])
    v = Matrix([[0,0],[1,0]])
    assert M.inv()*v*M==Matrix([[-y,-y*y],[1,y]])
    assert (M*H*M.inv())[0,1].expand()==-c*y*y-2*a*y+b
    print("determinant, five slope derivatives and two flags verified symbolically")


def slope():
    cnt=0
    rng=Random(137)
    for i in range(3000):
        n=rng.randrange(6,25)
        k=rng.randrange(1,n)
        l=2*n-k
        h=rng.randrange(1,30)
        X=2**n
        s=rng.randrange(X,2*X)
        S=2**l
        B=rng.randrange(S)
        T=rng.randrange(2**h)
        def rho(z,u):
            return F(sum((j+1)*2**(u-j-1)*((z>>(u-j-1))&1) for j in range(u)),2**u)
        x0=F(B,S)
        x=F(B*2**h+T,S*2**h)
        t=F(T,2**h)
        w=rho(B,l)
        z=s*x+rho(B*2**h+T,l+h)
        assert -S*(s*x0-z+w)/s-t == (l*t+rho(T,h))/s
        assert x==x0+t/S
        cnt+=1
    print("exact prefix-tail identities",cnt)


def words():
    total=0
    outside=0
    for m in range(3,18):
        good=0
        for x in product((0,1), repeat=m):
            total+=1
            marks=[i for i in range(m-1) if x[i]==x[i+1]]
            pair=next(((i,j) for i,j in zip(marks,marks[1:]) if (j-i)%2),None)
            if pair is None:
                good+=1
                continue
            outside+=1
            i,j=pair
            w=x[i:j+2]
            h=j-i
            v=sum((b^x[i])*2**(h+1-t) for t,b in enumerate(w))
            assert 6*(v+1)==2**(h+2)-2
        assert good**2<=2**(m+4)
    print("word count and maximal tail for opposite parities",outside,"of",total)


def matches():
    # Two interior paths sharing digits, some taken by complementing.
    occurrences=0
    meaningful=0
    for n in range(3,8):
        N=1<<n
        L=2*n
        table={}
        for s in range(N,2*N):
            for z in range(1,s+1):
                y=z
                big=0
                for i in range(1,L+1):
                    b,y=divmod(2*y-1,s+i)
                    y+=1
                    big=big*2+b
                for w,r,t in ((big,z,y),((1<<L)-1-big,s+2-z,s+L+2-y)):
                    if w in table and table[w][0]!=s:
                        s0,r0,t0=table[w]
                        g=gcd(r-r0,s-s0)
                        a,q=(r-r0)//g,(s-s0)//g
                        E=(1<<L)*a-q*w
                        assert (s-s0)*E==q*(t-t0)
                        assert q*r-s*a==q*r0-s0*a
                        occurrences+=1
                        if 0<a<q and q&(q-1):
                            meaningful+=1
                    else:
                        table[w]=(s,r,t)
    print("shared words with equal intercept",occurrences,"non-dyadic slopes",meaningful)


if __name__=="__main__":
    algebra()
    slope()
    words()
    matches()
