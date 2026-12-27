"""Verify the two-pair invariant for unpaired words, including the 3-step rule."""
from random import Random

P8='1011011100111100011010100'
P6='111111100110'

def push(D,n,b):
    return {y for x in D for y in (2*x,2*x+(2*b-1)*n) if -n-1<=y<=n+1}

def follow(t,D,w):
    for n,b in enumerate(w,t+1):
        D=push(D,n,int(b))
        assert 0 not in D
    return D

def lead(t,w):
    a=follow(t,set(range(-t-1,t+2,2)),w)
    m=t+len(w)
    q=0
    for n,b in enumerate(w,t+1):q=2*q+int(b)*n
    assert len(a)==2 and min(a)<0<max(a) and max(a)-min(a)==m
    assert (q>>len(w))==((q+m+2)>>len(w)) and q%2**len(w)
    print('prefix',t,w,m,sorted(a),'interval numerators',q,q+m+2,'denom',2**len(w))
    return m,-min(a),max(a)

def branches(m,a,b):
    e=m+2-a-b
    assert e>=2 and not e&(e-1)
    inv=a>b
    u,v=sorted((a,b))
    if v-u<=e:
        assert m>=18 and (e==2 or m>=32*e)
        c=e-1+v-u
        opts=[('110',m+3-4*c,4*c,'near')]
    else:
        opts=[('1',2*u,m+1-2*u,'reset')]
        if m>=1024 and 4*e*e<=m:
            opts=[(*opts[0][:-1],'free'),('0',2*u,2*v-(m+1),'free')]
    for w,x,y,tag in opts:
        if inv: w=w.translate(str.maketrans('10','01'));x,y=y,x
        assert x>0 and y>0
        assert follow(m,{-a,b},w)<={-x,y}
        ne=m+len(w)+2-x-y
        assert ne in (2,2*e)
        if m>=1024:assert ne*ne<=m+len(w)
        yield w,x,y,tag

def exhaustive():
    cnt=near=0
    for m in list(range(18,380))+list(range(1024,1170))+[2048,4096,8188,16384]:
        j=1
        while j==1 or (m>=1024 and 4**j<=m):
            e=2**j
            for a in range(1,m+2-e):
                b=m+2-e-a
                for w,x,y,tag in branches(m,a,b):
                    cnt+=1
                    near+=tag=='near'
            j+=1
    print('branch inclusions',cnt,'near blocks',near)

def monte(seed,m,a,b,end):
    rand=Random(seed)
    D={-a,b}
    free=near=reset=0
    while m<end:
        options=list(branches(m,a,b))
        w,x,y,tag=rand.choice(options)
        D=follow(m,D,w)
        assert D<={-x,y}
        m+=len(w);a=x;b=y
        free+=int(tag=='free')
        near+=int(tag=='near')
        reset+=int(tag=='reset')
    print('sample',seed,m,'free',free,'forced single',reset,'near blocks',near)

def integer_checks():
    for t,w in [(8,P8),(6,P6)]:
        n=t+len(w)
        q=sum((t+j)*2**(len(w)-j)*int(b) for j,b in enumerate(w,1))
        for r in range(t+3):
            assert not 0<=2**len(w)*r-q<=n+2
    # All odd and even origins among allowed interior states (1,...,9).
    e={min(x,10-x) for x in (2,4,6,8)}
    o={min(x,10-x) for x in (1,3,5,7,9)}
    for m in range(9,17):
        e={min(2*x,m+2-2*x) for x in e}
        o={min(2*x,m+2-2*x) for x in o}
        assert (o<=e)==(m==16)
    print('t=8 folded even and odd at 16',sorted(e),sorted(o))

if __name__=='__main__':
    start=lead(8,P8)
    lead(6,P6)
    integer_checks()
    exhaustive()
    monte(177356,*start,2**18)
