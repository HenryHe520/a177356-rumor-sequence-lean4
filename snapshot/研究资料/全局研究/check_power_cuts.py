"""Integer construction of actual mergers at a high power of 2 times an odd factor."""
from functools import lru_cache

def number(bits):
    x=0
    for b in bits:
        x=2*x+b
    return x


def weighted(bits):
    y=0
    for j,b in enumerate(bits,1):
        y=2*y+j*b
    return y


def strict(t, r, scale, k):
    # Start with r/scale, return bits and scaled remainder.
    out=[]
    for i in range(t+1,t+1+k):
        take=int(2*r>i*scale)
        r=2*r-i*scale*take
        out.append(take)
        assert 0<r<(i+2)*scale
    assert r%scale==0
    return out,r//scale


def signed(t,x):
    # At these small auxiliary layers choose a shortest signed completion.
    if not x:return []
    prev={x}
    rows=[]
    for i in range(t+1,t+300):
        row={}
        for y in sorted(prev):
            for b in (0,1,-1):
                z=2*y-i*b
                if abs(z)<i:
                    row.setdefault(z,(y,b))
        rows.append(row)
        prev=set(row)
        if 0 in row:break
    assert 0 in prev
    z=0
    out=[]
    for row in reversed(rows):
        z,b=row[z]
        out.append(b)
    assert z==x
    return out[::-1]


@lru_cache(None)
def junction(j,left=4):
    k=3*j.bit_length()+3
    p,x=strict(j,left,4,k)
    q,y=strict(j,8-left,4,k)
    diff=x+y-j-k-2
    for b in signed(j+k,diff):
        p.append(int(b==1))
        q.append(int(b>=0))
    w=[1]+p
    v=[0]+[1-x for x in q]
    assert weighted([0]*(j-1)+w)==weighted([0]*(j-1)+v)
    assert 0<number(p)<(1<<len(p))
    assert 0<number(q)<(1<<len(q))
    return w,v


@lru_cache(None)
def head(ell,A,B):
    # 1<=A,B<=2^(ell+1), target (A-1/4)/2^ell and similarly B.
    scale=1<<(ell+2)
    h=2*ell+10
    x,X=strict(0,4*A-1,scale,h)
    y,Y=strict(0,4*B-1,scale,h)
    for b in signed(h,X-Y):
        x.append(int(b>0))
        y.append(int(b<0))
    assert weighted(x)-weighted(y)==(A-B)<<(len(x)-ell)
    return x,y


def realize(a,q,j,b,alpha,extra=0,bar=0):
    # A dyadic breakpoint b * 2^(-j). b is odd.
    assert q%2 and b%2
    M=q<<a
    x,y=junction(j,alpha)
    base=[0]*(j-(b.bit_length()))+[int(d) for d in bin(b)[2:-1]]
    assert len(base)==j-1
    x=base+x
    y=base+y
    assert weighted(x)==weighted(y)
    ell=max(12,len(x)-a+2,extra)
    d=a+ell
    x=x+[0]*(d-len(x))
    y=y+[0]*(d-len(y))
    nx,ny=number(x),number(y)
    div=1<<(ell+1)
    A=div-q*nx%div
    B=div-q*ny%div
    X,Y=head(ell,A,B)
    p=len(X)
    first_nonzero=j-b.bit_length()+1
    assert p+3<min(first_nonzero,a-2),(p,first_nonzero,a)
    gap=min(first_nonzero,a-2)-p-2
    assert 0<=bar<(1<<gap)
    extra_bits=list(map(int,format(bar,'0'+str(gap)+'b')))
    for old,top in [(x,X),(y,Y)]:
        old[:p]=top
        old[p+1:p+1+gap]=extra_bits
    x0,y0=number(x),number(y)
    z=(A<<a)-weighted(x)
    assert z==(B<<a)-weighted(y)
    assert (1<<(a-3))<z<(1<<(a-1))
    r,s= (q*x0+A)//div,(q*y0+B)//div
    assert 0<r<M//2 and 0<s<M//2
    assert r!=s
    for m0,w in [(r,x),(s,y)]:
        assert (m0<<(d+1))==M*number(w)+weighted(w)+z
        v=m0
        for i,digit in enumerate([0]+w,M):
            assert 2*v//i==digit
            v=2*v%i
            assert v
        assert v==z
    return r,s,z,d,p,gap


def near(a,q):
    assert q>0 and q%2
    if q*4<=3*a:
        c,b,alpha=0,1,4
    else:
        c=q.bit_length()
        b=(-pow(q,-1,1<<c))%(1<<c)
        if not (((q*b+1)>>c)&1):
            b+=1<<c
        alpha=7
    j=a-1+c
    r,s,z,d,P,gap=realize(a,q,j,b,alpha)
    delta=r-s
    assert s%2==1 and r%2==0 and delta%(4*q)==1,(a,q,r%2,s%2,delta%(4*q))
    M=q<<a
    first,second=r//2,(s+M-1)//2
    assert 2*first%(M-1)==r and 2*second%(M-1)==s
    assert (first-second)%(2*q)==1
    nr,ns,nz,_,_,_=realize(a,q,j,b,alpha,bar=(1<<gap)-1)
    assert nr-r==ns-s==q*(1<<(a-1-(P+gap+1)))*((1<<gap)-1)
    return d-a,P,gap


def tree(a,h):
    # All dyadic splits in the first full period 1..2^h.
    edges=[]
    for r in range(1,1<<h):
        v=(r&-r).bit_length()-1
        b=r>>v
        i,j,_,d,p,gap=realize(a,1,a-1-v,b,4)
        x=1+(j-1)%(1<<h)
        y=1+(i-1)%(1<<h)
        assert r-(1<<v)<x<=r<y<=r+(1<<v)
        edges.append((x,y))
    parents=list(range((1<<h)+1))
    def leader(x):
        while parents[x]!=x:
            x=parents[x]
        return x
    for x,y in edges:
        x,y=leader(x),leader(y)
        assert x!=y
        parents[x]=y
    assert len({leader(x) for x in range(1,(1<<h)+1)})==1
    print("all cuts, a",a,"bits",h,"edges",len(edges),"connected",flush=True)




if __name__=='__main__':
    for a in (256,512,1024):
        odds=sorted(set(list(range(1,120,2))+[a*3//4-1,a*3//4+1,a-1,a+1,5*a-1,2**17+9,2**30-3]))
        vals=[near(a,q) for q in odds]
        print("odd factors, a",a,"cases",len(vals),"max extra",max(v[0] for v in vals),
              "max correction length",max(v[1] for v in vals),
              "min free bits",min(v[2] for v in vals),flush=True)
    tree(512,10)
    tree(1024,8)
    print("OK")
