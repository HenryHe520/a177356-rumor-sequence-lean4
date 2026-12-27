"""Exact checks of the three-window shifts, signs and primitive vector."""
from fractions import Fraction as F
from math import gcd
from random import Random
from pathlib import Path
import re

def frac(bits):
    u=s=0
    for j,b in enumerate(bits,1):
        u=2*u+b
        s=2*s+j*b
    return F(u,1<<len(bits)),F(s,1<<len(bits))

def integer(bits):
    x=0
    for b in bits:x=2*x+b
    return x

def step(k,i,r,flip,N):
    s=(1<<k)+i
    values=[r]
    word=[]
    for j in range(1,N+1):
        t=s+j
        b=int(2*r>t)
        r=2*r-b*t
        assert 1<=r<=t
        word.append(b^flip)
        values.append(r)
    if flip:values=[s+j+2-u for j,u in enumerate(values)]
    assert all(2*values[j]-values[j+1]==(s+j+1)*word[j] for j in range(N))
    return word,values

def trial(k,i,r,flip,rng):
    K=1<<(k.bit_length()-1)
    n=K.bit_length()-1
    N=2*k+5*n+8
    bits,vs=step(k,i,r,flip,N)
    M=1<<k
    y,wy=frac(bits[k:])
    z,wz=frac(bits[2*k:])
    assert y*M==integer(bits[k:2*k])+z
    x,wx=frac(bits)
    assert x*M==integer(bits[:k])+y
    for j,t,g in [(0,x,wx),(k,y,wy),(2*k,z,wz)]:
        assert vs[j]==(M+i+j)*t+g+F(vs[N],1<<(N-j))
    pp,qq=0,1
    for qq in range(1,K+1):
        pp=round(qq*y)
        if abs(qq*y-pp)<=F(1,K):break
    assert gcd(pp,qq)==1 and K*abs(qq*y-pp)<=1
    v=qq.bit_length()-1
    Q=1<<v
    y0=F(int(y*Q*Q),Q*Q)
    y0b,wy0=frac(bits[k:k+2*v])
    assert y0==y0b
    t=Q*Q*(y-y0)
    xs=Q*(qq*y0-pp)
    ys=F(qq,Q)
    assert abs(-xs/ys-t)<=F(Q,K)
    assert 1<=ys<2 and 0<=t<1
    d=vs[k]-integer(bits[k:2*k])
    px=Q*((k+i)*y0-d)
    py=F(k+i,Q)
    m=rng.randint(0,v)
    L=1<<m
    A,j=divmod(int(Q*z),L)
    u=Q*z-int(Q*z)
    X=px+Q*wy0+A*L+j
    assert X+t*py+u==-Q*(wy-wy0+F(vs[N],1<<(N-k)))
    assert 0<=wy-wy0<=F(2*v+2,Q*Q)
    assert abs(X+t*py+u)<=F(2*v+3,Q)
    assert A==integer(bits[2*k:2*k+v-m])
    assert j==integer(bits[2*k+v-m:2*k+v])
    # Word identity at two further offsets, independent of the choice of k.
    for _ in range(2):
        m=rng.randrange(1,n+3)
        a=rng.randrange(n+1)
        U=integer(bits[a:a+m]);V=integer(bits[a+k:a+k+m])
        W=sum(j*(U&(1<<j)) for j in range(m))
        E=vs[a+m]-integer(bits[a+m:a+m+k])
        assert 0<=E<=i+a+m+3
        assert (W-(i+a+m)*U-V-E)%(1<<m)==0
    return v

def validate_lemmas():
    # Both covering losses and the exponent from the frequency integral.
    A=F
    assert (A('2.97')-2-A('.21'))*A('.01') > A('.007')
    assert 2000*A('.03')+61-1000*A('.55') < -300
    assert A('.21')+A('.61')+A('1.01')+A('.01')+A('.022') < 2*A('.98')-A('.06')
    assert 1000*(A('.55')-A('.6'))+A('.022') < -A('.06')
    assert A('2.97') > A('2.55')+A(300,10000)
    # Right basis coordinates for explicit rational examples.
    for c in range(-7,8):
        for d in range(-7,8):
            if not c and not d:continue
            for r in [F(-7,3),0,F(2,5)]:
                a=F(d,c*c+d*d)+r*c
                b=F(-c,c*c+d*d)+r*d
                assert a*d-b*c==1 and c*d+d*(-c)==0
    root=Path(__file__).parent
    docs=[]
    for p in ['格子上沿同一方向的稀疏整数平移','每条内点路径的商字拓扑熵严格超过五分之三','半熵附近同一位置各个尺度上的高低代价区间']:
        s=(root/(p+'.md')).read_text(encoding='utf-8')
        local=[x for x in re.findall(r'\]\(([^)]+)\)',s) if '://' not in x]
        assert all((root/name).is_file() for name in local)
        assert s.count('$$')%2==0 and s.count('$')%2==0
        docs.append(len(local))
    print('exponent margins and basis identities OK, local links checked',docs,flush=True)

if __name__=='__main__':
    validate_lemmas()
    rng=Random(195)
    total=0;den={}
    for k in [16,21,31,32,33,57,63,64,85,95,127,128,141,167,191,230,253,256]:
        for j in range(64):
            i=rng.randrange(1+k//4)
            S=(1<<k)+i
            r=[1,2,S//2,S//2+1,S-1,S][j] if j<6 else rng.randrange(1,S+1)
            for flip in (0,1):
                v=trial(k,i,r,flip,rng)
                den[v]=den.get(v,0)+1
                total+=1
    print('path cases',total,'window checks',2*total,'denominator bins',sorted(den.items()))
