"""Finite residue proof for valuations, followed by direct integer tests."""
from itertools import product
def W(x):
    a=0
    while x:
        p=x&-x
        a+=(p.bit_length()-1)*p
        x-=p
    return a

def f(a,x):
    return a*x+2-W(x)

def edges(u,b):
    assert b%2==0 and u%2==1
    Q=1<<(b+1)
    for a,x in product(range(0,Q,2),range(1,Q//2,2)):
        r=f(a,x)%Q
        options=[(r&-r).bit_length()-1] if r else range(b+1,b+1+Q)
        for s in options:
            a1=(a+u-s)%Q
            dur=1+(s%2==0)
            for z in range(1,Q//2,2):
                if (z<<s)%Q!=r:continue
                end=(a1,z) if dur==1 else ((a1+u)%Q,f(a1,z)%(Q//2))
                assert end[0]%2==0 and end[1]%2==1
                yield (a,x),end,s,dur

def certify(u,b,p,q):
    D={a:0 for a in product(range(0,2<<b,2),range(1,1<<b,2))}
    E=list(edges(u,b))
    for _ in range(len(D)):
        old=D.copy()
        for a,z,s,t in E:
            D[z]=min(D[z],old[a]+q*s-p*t)
        if D==old:break
    assert all(q*s-p*t>=D[z]-D[a] for a,z,s,t in E)
    print("u",u,"mod",2<<b,"rate",p,q,"states",len(D),"edges",len(E),
          "min potential",min(D.values()),"start",D[((u-3)%(2<<b),1)])
    if b==2:print("  values",list(D.values()))

def test():
    cnt=0
    for u in range(9,512,2):
        r=2
        h=((u-1)&(1-u)).bit_length()-1
        for j in range(1,80):
            r=(j*u-2)*r+2-W(r-1)
            v=(r&-r).bit_length()-1
            if u%4==3:
                assert (5*v>=7*j-20 if u%8==3 else 3*v>=5*j-20)
                if u%16==3:assert 11*v>=17*j-100
                if u%32==31:assert 11*v>=21*j-100
            if u%8==5:
                assert v==j+1+(j%4==1)
            if u%8==1 and h%8 in (3,4,5,6):
                assert 0<=v-j-1-2*((h-1)//2)<=1
            if u%8==1 and h%8==0:
                assert 0<=v-j-1-2*((h-1)//2)<=1
            cnt+=1
    print("direct valuation tests",cnt)

if __name__=="__main__":
    for u,b,p,q in [(3,2,7,5),(7,2,5,3),(3,4,17,11),(19,4,17,11),(31,4,21,11)]:
        certify(u,b,p,q)
    test()
