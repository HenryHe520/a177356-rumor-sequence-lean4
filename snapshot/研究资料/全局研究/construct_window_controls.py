"""Construct an actual interval of starting residues with specified observations.
No arithmetic in the constructor uses floats or a search over starting residues.
"""
from random import Random

def weight(u):
    w=0
    while u:
        t=u&-u
        w+=(t.bit_length()-1)*t
        u-=t
    return w

def F(a,u):
    return a*u-weight(u)

def forward(m,z,k,strict=True):
    word=0
    for j in range(m+1,m+k+1):
        z*=2
        bit=(z>j) if strict else (z>=j)
        z-=j*bit
        word=2*word+bit
    return z,word

def costs(n,a,b):
    return [1+(a+(i+1)*n+1).bit_length() for i in range(b)]

def preimage(a,p,h,target,r):
    # Require V_a(x) in the cell r-I_h(target), using all of one p-cell.
    assert 0<=target<1<<h and 1<=r<=a+2
    w=1<<(p-h)
    lo=((r<<h)-target-1)*w
    hi=lo+w
    assert w>=2*(a+p+2)
    u=(1<<p)-1
    f=((a+2)<<p)-(a+p+2)
    assert f>=lo
    for k in reversed(range(p)):
        delta=(a+p-k)<<k
        if f-delta>=lo:
            u-=1<<k
            f-=delta
    assert f==F(a+p,u) and lo<=f and f+a+p+2<=hi
    return u

def pull(n,a,L,U,controls,h,v):
    S=(1<<n)+a-L
    assert n>=8 and a>=0 and 0<=U<1<<L
    q=costs(n,a,len(controls))
    assert h>=0 and L+sum(q)+h<=n-4 and 0<=v<1<<h
    p=h
    for i in range(len(q)-1,-1,-1):
        v=preimage(a+i*n,p+q[i],p,v,controls[i])
        p+=q[i]
    v+=(U<<p)
    p+=L
    # Strict interior: (z-2)/S and z/S both in the same open cylinder.
    lo=(v*S>>p)+3
    hi=((v+1)*S-1)>>p
    assert 1<=lo<=hi<=S
    return lo,hi

def taboo(n,a,L,b,h,forbidden):
    S=(1<<n)+a-L
    T=S+L+b*n
    exclude=set()
    for m,z in forbidden:
        assert S<=m<=T and 1<=z<=m
        y,_=forward(m,z,T-m)
        _,v=forward(T,y,h)
        exclude.add(v)
    assert len(exclude)<1<<h
    v=0
    while v in exclude:v+=1
    return v,len(exclude)

def bad_traces(n,a,L,b):
    S=(1<<n)+a-L
    for m in range(S,S+L+b*n+1):
        for z in [1,2,m]:
            yield m,z

def verify(n,a,L,U,controls,h,v,z,actual=False):
    S=(1<<n)+a-L
    M=1<<n
    m=S
    allwords=[]
    for k in [L]+[n]*len(controls)+[h]:
        x=z
        w=0
        for _ in range(k):
            if actual and m<=M+a+n*len(controls):
                assert 2<z<m
            m+=1
            bit,z=divmod(2*z-1,m)
            z+=1
            w=2*w+bit
        allwords.append((x,w))
    assert allwords[0][1]==U and allwords[-1][1]==v
    for i,r in enumerate(controls):
        x,w=allwords[i+1]
        assert x-w==r
        nxt=allwords[i+2][0]
        assert F(a+(i+1)*n,w)+nxt==M*r
    u=U
    for i,r in enumerate(controls):
        wi=allwords[i+1][1]&((1<<L)-1)
        u=(-F(a+i*n,u)-r)% (1<<L)
        assert u==wi
    return allwords[-1][0]

def self_test():
    rng=Random(120244)
    tests=0
    for n in [24,33,49,64,79,102,128,255,311,512]:
        for a in [0,1,9,n,3*n+1]:
            for b in [1,2,3,5,10,18]:
                slack=n-4-sum(costs(n,a,b))
                if slack<1: continue
                for h in [0,1,slack//2,slack]:
                    L=slack-h
                    for t in range(5):
                        U=rng.randrange(1<<L)
                        controls=[1 if t==0 else a+i*n+2 if t==1 else rng.randint(1,a+i*n+2) for i in range(b)]
                        v=rng.randrange(1<<h)
                        lo,hi=pull(n,a,L,U,controls,h,v)
                        for z in [lo,hi,(lo+hi)//2]:
                            verify(n,a,L,U,controls,h,v,z)
                            tests+=1
    print("starting residues verified",tests,flush=True)

def sample(n,a,L,b):
    h=(3*(L+b*n+1)).bit_length()
    controls=[1 if i%3==0 else a+i*n+2 if i%3==1 else (a+i*n)//2+1 for i in range(b)]
    U=((1<<L)-1)//3
    v,excluded=taboo(n,a,L,b,h,bad_traces(n,a,L,b))
    lo,hi=pull(n,a,L,U,controls,h,v)
    for z in [lo,hi,(lo+hi)//2]:
        verify(n,a,L,U,controls,h,v,z,actual=True)
    print("n",n,"a",a,"L",L,"b",b,"h",h,"excluded terminal prefixes",excluded,"chosen",v)
    print("U",U,"controls",*controls)
    print("inclusive start interval",lo,hi,"length",hi-lo+1,flush=True)

if __name__=='__main__':
    self_test()
    sample(64,0,19,3)
    sample(128,3,42,6)
    sample(256,0,68,12)
