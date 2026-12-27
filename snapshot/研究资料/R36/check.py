"""Exact arithmetic tests. The lift search does not need a forward orbit."""
from fractions import Fraction
from math import isqrt
def weight(i):return Fraction(i+2,1<<(i+1))
def pair(j,r):
    a,y=divmod(2*r,j+2)
    b,t=divmod(2*y,j+3)
    return a,b,t
def debt(j,r):return 8*r*weight(j+3)-2*r*weight(j+1)
def cost(j,r,d):
    g=abs(9*r-3*d*(j+3)+6*(d//2)-2*d)
    return 9*(j+3)-g+19*max(0,7-g)
def verify_pairs():
    n=0
    for j in range(4,514,2):
        assert 2*weight(j)==weight(j-1)+debt(j,1)
        for r in range(1,j+1):
            a,b,t=pair(j,r)
            d=2*a+b
            assert debt(j,r)==Fraction(r,1<<j)==a*weight(j)+b*weight(j+1)+debt(j+2,t)
            assert cost(j+2,t,d)<cost(j,r,d)
            assert 4*cost(j,r,d)>=27*j+63
            n+=1
    print('signed two-position checks',n)
def first(m,H):
    r=1
    C=0
    for h in range(1,H+1):
        bit,r=divmod(2*r,m+h)
        C=2*C+bit
        if not r:return h,C
    return None
def moment(C):return sum(i<<i for i in range(C.bit_length()) if (C>>i)&1)
def identify(h,C):
    # Recover T by the terminal equation; test all proper suffixes.
    if C%2==0 or h%2==0 or C>=1<<h:return None
    M,r=divmod((1<<h)+moment(C),C)
    T=M-h
    if r or T<5 or T%2==0:return None
    for l in range(1,min(h,C.bit_length()+1)):
        c=C% (1<<l)
        z,rem=divmod(M*c-moment(c),1<<l)
        if rem or not 0<z<M-l:return None
    return T
def divisors(n):
    for c in range(1,isqrt(n)+1):
        if n%c==0:
            yield c
            if c*c!=n:yield n//c
def lifts(X):
    out={}
    L=(2*X).bit_length()-1
    for k in range(2,L+1,2):
        for C in divisors((1<<k)-1):
            for h in range(3,L+1,2):
                T=identify(h,C)
                if not T:continue
                D=((1<<k)-1)//C<<h
                U=T+D-k
                if U<=X:
                    assert T<U and U%2 and identify(h+k,C)==U
                    assert first(T,h)==(h,C) and first(U,h+k)==(h+k,C)
                    out.setdefault(U,[]).append((T,h,k,C))
    return out
def check_lifts():
    X=2**18
    found=lifts(X)
    full={}
    for T in range(5,X,2):
        f=first(T,2*(2*X).bit_length())
        if f:
            h,c=f
            assert identify(h,c)==T
            for k in range(2,h-2,2):
                m=identify(h-k,c)
                if m:
                    assert m<T
                    full.setdefault(T,set()).add((m,h-k,k,c))
    assert {u:set(vals) for u,vals in found.items()}==full
    print('cross-check all odd T <',X,'distinct lifted inputs',len(found),'certificates',sum(map(len,found.values())))
    print('small input list',sorted(found))
    print('examples',[(u,found[u]) for u in sorted(found) if found[u][0][-1]!=1][:8])
    for e in (20,24,28,32):
        A=lifts(1<<e)
        print('X',1<<e,'distinct lifted inputs',len(A),'certificates',sum(map(len,A.values())),
              'distinct codes',len({c for vals in A.values() for T,h,k,c in vals}))
    assert identify(7,11)==7
    for z in (1,2,3,4,6,10,20,50,100):
        T=7+128*((1<<(10*z))-1)//11-10*z
        assert first(T,7+10*z)==(7+10*z,11)
    print('lift example C=11, checked through h=1007')
def check_threshold():
    n=0
    for C in range(1,4096,2):
        s=C.bit_length()
        A=max(Fraction(l*(1<<l)-moment(C%(1<<l)),(1<<l)-C%(1<<l))
              for l in range(1,s+1))
        assert A<=(2<<s)-2
        for h in range(s|1,2*s+12,2):
            M,r=divmod((1<<h)+moment(C),C)
            T=M-h if not r and M>=h+5 and M>A else None
            assert T==identify(h,C)
            if h>=2*s+1 and not r:assert T
            if T:assert first(T,h)==(h,C)
            n+=1
    C=15515
    assert (1<<19)+moment(C)==46*C and identify(19,C) is None
    assert first(27,19)==(5,1)
    p=next(k for k in range(2,2*C+1,2) if pow(2,k,C)==1)
    T=identify(19+p,C)
    assert p==1484 and T and first(T,19+p)==(19+p,C)
    print('strict threshold checks',n,'false word at h=19, C=15515; first valid h=1503')
def shadow():
    # The two periodic points 1/3, 2/3 suffice for these example polynomials.
    for h in [128,256,512,1024]:
        L=h//8
        word=('1'*L+'2'*L)*3
        x=Fraction(int(word,4),4**len(word))+Fraction(1,3*4**len(word))
        v=4**h/(1+x)
        m=2*(v.numerator//(2*v.denominator))+1
        j=m-2*h-1
        assert j%2==0 and j>=4
        r=1
        for i in range(h):
            a,b,r=pair(j+2*i,r)
            assert a==0 and b==(i==h-1)
        assert r==4**h-m
        for i,d in enumerate(word):
            a,b,r=pair(m-1+2*i,r)
            assert 2*a+b==int(d) and r
        print('shadow h',h,'input bits',j.bit_length(),'alternating runs',6,'pairs per run',L)
if __name__=='__main__':
    verify_pairs()
    check_lifts()
    check_threshold()
    shadow()
    print('PASS')
