"""AP products, their derivatives, odd parts, and the digit equations with translations."""
from random import Random


def v(x):
    assert x
    x=abs(x)
    return (x & -x).bit_length()-1


def pairs(p,a,n,mod):
    u,d=1,0
    out=[(u,d)]
    for i in range(n):
        u,d=(p+a*i)*u%mod, ((p+a*i)*d+u)%mod
        out.append((u,d))
    return out


def even_step():
    cnt=slopes=0
    for p in range(-13,14,2):
        for a in range(-16,17,2):
            if a==0 and abs(p)==1: continue
            P=pairs(p,a,(1<<10)+20,1<<30)
            for m in range(1,10):
                for i in range(10):
                    for j in range(2):
                        A=P[i+(1<<m)][j]-P[i][j]
                        B=P[i+(2<<m)][j]-P[i][j]
                        assert A%(1<<m)==0
                        assert (B-2*A)%(1<<(2*m))==0
                        cnt+=1
            for j in [0,1]:
                nums=[((P[i+(1<<10)][j]-P[i][j])>>10)%512 for i in range(3)]
                assert any(nums)
                slopes+=1
    print("even steps: difference checks",cnt,"nonzero column slopes",slopes)


def odd_step():
    count=0
    for a in [1,-1,3,-7,13]:
        for p in [-7,-2,0,1,15,59]:
            if (-p)%a==0 and -p//a >=0: p+=a*(1-p//a)
            S=9
            i=(-p*pow(a,-1,1<<S))%(1<<S)
            assert p+a*i
            b=4
            mod=(1<<b)
            prod=1
            z0, z1=1,0
            for j in range(i+1):
                r=p+a*j
                z0,z1=r*z0,r*z1+z0
            assert v(z1)==v(z0)-v(p+a*i)
            A,B=z0>>v(z0),z1>>v(z1)
            for j in range(1,1<<(S-b)):
                r=p+a*(i+j)
                z0,z1=r*z0,r*z1+z0
                prod=prod*a*(j>>v(j))%mod
                for z,c in ((z0,A),(z1,B)):
                    assert ((z>>v(z))-c*prod)%mod==0
                    count+=1
    print("odd steps: normalized product and derivative",count)


def windows():
    rng=Random(95980)
    checks=roots=0
    for n in [4,5,7]:
        for R in ([1,2] if n<7 else [1]):
            for A,P in [(1,-5),(1,-1),(1,0),(1,1),(2,1),(4,3),(6,-18),(6,8)]:
                k=A*(1<<(R*n))+2
                M=(1<<k)+P*(1<<(R*n))+13
                last=4*k+6*R*n
                # Exact layer recurrence, keep all short word prefixes.
                x=rng.randrange(1,M)
                z=[x]
                word=[0]
                bits=[]
                for b in range(1,last+1):
                    flag,x=divmod(2*x,M+b)
                    assert flag in (0,1)
                    z.append(x)
                    bits.append(str(flag))
                    word.append(((2*word[-1])+flag)&((1<<n)-1))
                for j in range(4):
                    for i in range(j+1):
                        for u in range(R):
                            l=i*k+(R*(j-i)+u)*n+n
                            f=word[l]
                            w=sum((d<<d) for d in range(n) if f>>d&1)
                            assert (w-(M+l)*f-z[l])%(1<<n)==0
                            c=13+2*i+(R*(j-i)+u)*n+n
                            K=int("".join(bits[l:l+k]),2)
                            Y=int("".join(bits[l:l+R*n]),2)
                            E=z[l]-K-(P+i*A)*Y
                            assert abs(E)<=abs(c)+3+abs(P+i*A)
                            assert (w-(M+l)*f-word[l+k]-(P+i*A)*word[l+R*n]-E)%(1<<n)==0
                            checks+=1
                            roots+=int(P+i*A==0)
    print("translated window equations",checks,"zero leading coefficients",roots)


if __name__=="__main__":
    even_step()
    odd_step()
    windows()
