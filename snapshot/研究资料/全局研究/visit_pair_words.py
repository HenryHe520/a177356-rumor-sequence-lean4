"""Two-layer tests. Calculate histories and future words independently."""
from random import Random
from fractions import Fraction
prng=Random(1773561224)

def W(x):
    return sum((1<<i)*i for i in range(x.bit_length()) if (x>>i)&1)
def avg(d):
    return (Fraction(d+2,2),Fraction(d+1,4),Fraction(1,2),Fraction(1,4))

def means(d):
    b=1<<d
    ww=[W(x) for x in range(2*b)]
    v=[0]*4
    for s in range(-b,b):
        for w in range(2*b):
            a=(s*w-ww[w])%(b*2)
            if a%b:continue
            v[0]+=1
            v[1]+=int(a==b)
            v[2]+=(w&1)
            v[3]+=int(a==b and w&1)
    val=tuple(Fraction(x,4*b) for x in v)
    assert val==avg(d),(d,val)
    print('d',d,'VV,VH,HV,HH',*val)

def future(z,m,h):
    a=0
    for _ in range(h):
        m+=1
        q,z=divmod(2*z,m)
        a=2*a+q
    return z,a

def test(n,k,rep):
    M=1<<n
    r=prng.randint((1<<(k-1))+1,1<<k)
    N=min(k,M//r)
    ell=n-k
    good=near=unaligned=0
    for i in range(rep):
        d=prng.randrange(0,min(10,(N//4).bit_length()))
        b=1<<d
        u=prng.randint(-(N//8),N//8)
        m=M-ell+u
        h=n-d
        m1=m+h
        for side in (0,1):
            if i%3==0:Y=prng.randrange(3,r+1)
            elif i%3==1:Y=b*prng.randrange(3,r//b+1)
            else:Y=b*prng.randrange(3,r//max(2*b,abs(u))+1)
            z=m+2-Y if side else Y
            z1,a=future(z,m,h)
            A=(1<<h)-1-a if side else a
            end=m1+2-z1 if side else z1
            assert end==((M//b)*Y-m1*A+W(A))
            entered=min(z1,m1+2-z1)<=r
            if Y%b:
                assert not entered
                unaligned+=1
            else:
                q=Y//b
                E=W(q)-(k+u-d)*q
                assert A in (q,q-1)
                if A==q:assert end==E
                else:assert m1+2-end==2*(q&-q)-E
                if entered:
                    H=(a&1 if z1<=r else 1-(a&1))
                    assert (q&1)==H
                    assert (A==q)==(end<=r)
                    near+=1
                good+=1
    print('n',n,'k',k,'width bits',r.bit_length(),'nonmultiples',unaligned,'aligned',good,'second visits',near)

def backwards(n,k,t,d,u):
    M=1<<n
    ell=n-k
    r=1<<k
    s=u-ell
    m=M+s
    S=m-t
    b=1<<d
    # Consecutive q through one complete residue period per word
    mod=1<<(t-d)
    lo=mod*8+1
    assert b*(lo+mod)<r
    check=[0]*4
    for w in range(2*b):
        v=(s*w-W(w))%(b*2)
        if v%b:continue
        check[0]+=1;check[1]+=v==b
        check[2]+=w&1;check[3]+=(w&1 and v==b)
    for side in range(2):
        got=[0]*4
        for w in range(1<<t):
            a=m*w-W(w)
            if a%b:continue
            q=lo+((-a//b-lo)%mod)
            Y=b*q
            zz=(a+Y)>>t
            z=S+2-zz if side else zz
            assert 1<=z<=S
            z1,w1=future(z,S,t)
            assert z1==(m+2-Y if side else Y)
            assert w1==((1<<t)-1-w if side else w)
            got[0]+=1;got[1]+=q&1
            got[2]+=w&1;got[3]+=q&w&1
        assert got==[a*(mod//2) for a in check]
    print('backwards n k t d u',n,k,t,d,u,'matrix twice',*check)

if __name__=='__main__':
    for d in range(11):means(d)
    for n,k in [(48,28),(120,72),(360,48),(480,450),(1000,600)]:
        test(n,k,1500)
    for d in range(6):backwards(64,32,15,d,d-3)
