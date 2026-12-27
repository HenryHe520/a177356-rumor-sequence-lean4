"""Check exact group merger times and long separation after a terminal."""
from itertools import product

def W(u):
    w=0
    while u:
        a=u&-u
        w+=(a.bit_length()-1)*a
        u-=a
    return w

def getsmall(t,z,limit=3000):
    X=0
    for m in range(t+1,limit):
        b,z=divmod(2*z,m)
        X=2*X+b
        if z==0:
            return m,X,m-t
    return None

def params(k,m,Y,n):
    bs=[(2<<i)-2 for i in range(1,k+1)]
    h=bs[-1]
    a=[d-i for i,d in enumerate(bs,1)]
    Y %= 1<<h
    r=m-h
    assert m>=2*h and n>=m+50
    B=sum(d<<(h-d) for d in a)
    T0=((W(Y)-(B<<r))*pow(Y,-1,1<<m)-m)%(1<<m)
    assert T0%(1<<h)==0
    t=(1<<n)+(1<<(m+16))+T0
    M=t+m
    w=(M*Y-W(Y))>>r
    x=sum(t>>d for d in a)+((w+B)>>h)
    assert (w+B)%(1<<h)==0
    # J via integer comparison to avoid floating-point logs
    J=0
    while max((m+20)*(J+1),20*(J+1))<=n-m-6 and n**(2*(J+1))<=1<<(n-m-6-20*(J+1)):
        J+=1
    return bs,r,t,w,x,J

def exact(k,m,Y,n):
    bs,r,t,w,x,J = params(k,m,Y,n)
    h=bs[-1]
    M=t+m
    E=[d<<(h-d) for d in bs]
    origin = list(product([0,1,2],repeat=k))
    masks = [sum(d for d,b in zip(E,c) if b==2) for c in origin]
    paths=[x-sum(b*(t>>d) for d,b in zip(bs,c)) for c in origin]
    assert min(paths)>0 and max(paths)<t
    groups={}
    for l in range(m+1):
        j = sum(d<=l for d in bs)
        assert len(set(paths)) == 2**j*3**(k-j)
        if l==h:
            assert paths==[w+d for d in masks]
        if l==m:
            assert paths==[d<<r for d in masks]
            groups=dict(zip(masks,paths))
            break
        assert min(paths)>0
        paths=[(2*z)%(t+l+1) for z in paths]
    assert len(groups)==2**k and not groups.pop(0)
    vals=list(groups.values())
    assert J>=1
    for j in range(J):
        expected=[]
        for z in vals:
            y=min(z,M+j*n+2-z)
            expected.append(2+(M-(1<<n)+(j+1)*n)*y-W(y-1))
        for l in range(1,n+1):
            s=M+j*n+l
            vals=[(v*2)%s for v in vals]
            small=[min(v,s+2-v) for v in vals]
            assert min(small)>=1<<r
            assert len(set(small))==2**k-1
        assert expected==small
    print('k',k,'m',m,'n',n,'origins',3**k,'first at m',2**k,'distinct nonzero groups',len(groups),'extra',J*n)
    return m*3**k+J*n*len(groups)

def main():
    total=0
    for k in (1,2):
        h=(2<<k)-2
        for n in [256,1024,4096]:
            total+=exact(k,1<<h,1,n)
    for t,klist in [(10,[1,2,3]),(18,[3,4,5,6])]:
        m,Y,steps=getsmall(t,1)
        print('source',t,1,'ordinary terminal',m)
        for k in klist:
            h=(2<<k)-2
            assert steps>=h
            for n in (4*m+160,8*m+512):
                total+=exact(k,m,Y,n)
    print('ordinary individual steps',total)
if __name__=='__main__':
    main()
