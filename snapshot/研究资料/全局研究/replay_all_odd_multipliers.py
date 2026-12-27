"""Construct selected actual ordinary pairs and replay them with no signed digits."""
from functools import lru_cache
from math import gcd
import check_all_odd_multipliers as cert

@lru_cache(None)
def prewords(p):
    row={0:0}
    for i in range(1,p+1):
        row={2*w+i*b:2*u+b for w,u in row.items() for b in (0,1)}
    return row

def prefix(P,l,q,u,v):
    th=[1+(-q*k-1)%(2<<l) for k in (u,v)]
    if P<=16:
        b=cert.fills(P,l)
        mask=b[th[0]-1]&b[th[1]-1]
        if not mask:return None
        j=(mask&-mask).bit_length()-1
        c=(3<<(P-l-2))-j
        row=prewords(P)
        return tuple(row[(t<<(P-l))-c] for t in th)
    h=20 if P==30 else 32
    x,y=[(2*t-1)<<(h-l-1) for t in th]
    A=B=0
    for i in range(1,h+1):
        delta=i<<(h-i)
        A,B=A*2+(x>delta),B*2+(y>delta)
        x-=delta*(A%2)
        y-=delta*(B%2)
    assert 0<x<=h and 0<y<=h
    row={x-y:(A,B)}
    for i in range(h+1,P+1):
        row={2*w-i*b:(a*2+(b>0),c*2+(b<0))
             for w,(a,c) in row.items() for b in (-1,0,1) if abs(2*w-i*b)<i}
    return row[0]

def make(P,a,l,q,u,v,states):
    pre=prefix(P,l,q,u,v)
    if pre is None:return None
    d=a+l
    w=0
    for i in range(d,a-3,-1):
        k=((u>>(d-i))&1)-((v>>(d-i))&1)
        w-=i*k
        assert not w%2
        w//=2
    for i in range(a-3,P+1,-1):
        for k in (0,-1,1):
            b=w-i*k
            if b%2==0 and 0<=i+b//2<=2*i and (states[i-1]>>(i+b//2))&1:
                u|=(k>0)<<(d-i)
                v|=(k<0)<<(d-i)
                w=b//2
                break
        else:raise AssertionError(i)
    assert not w
    S=q<<a
    res=[]
    for K,U in zip(pre,(u,v)):
        r=((q*K)<<(a-1-P))+(q*U>>(l+1))+1
        r0=r//2+(r%2)*(S//2)
        assert 0<r0<S-1 and 0<r<S//2
        assert 2*r0%(S-1)==r
        x=2*r%S
        X=0
        for i in range(1,d+1):
            bit,x=divmod(2*x,S+i)
            X=X*2+bit
            assert x
        assert X==(K<<(d-P))+U
        res.append((r,r0,x))
    assert res[0][2]==res[1][2]
    return res[0][0]-res[1][0],res[0][1]-res[1][1]

def replay(a,qs):
    P,L=((14,6) if a<29 else (16,8 if a==32 else 7) if a<47
         else (30,12) if a<61 else (46,22))
    states={P+1:1<<(P+2)}
    for j in range(P+2,a-2):
        states[j]=cert.advance(states[j-1],j)
    hits=last=0
    for q in qs:
        g1=q<<(a-1)
        g2=q<<(a-2)
        for l in range(L+1):
            for u,v in cert.expand(l,cert.tails(a,l,states[a-3])):
                h=(q*u>>(l+1))+1
                k=(q*v>>(l+1))+1
                if gcd(g1,h-k)==g1 and gcd(g2,h//2-k//2)==g2:continue
                ans=make(P,a,l,q,u,v,states)
                if ans is None:continue
                d,e=ans
                assert (d-h+k)%(4*q)==(e-h//2+k//2)%(2*q)==0
                g1,g2=gcd(g1,d),gcd(g2,e)
                hits+=1
                last=max(last,l)
                if g1*g2==1:break
            if g1*g2==1:break
        assert g1==g2==1,(a,q,g1,g2)
    return hits,last

def main():
    n=pairs=top=0
    for a in list(range(25,66))+[80,111,127,170,255,288,1024,2048,4095]:
        qs=[1,3,5,17,33,65,257,513,1025,4097,(1<<78)-3,(1<<101)+1]
        if a==32:qs+=list(range(1,2048,2))
        hits,last=replay(a,qs)
        n+=len(qs)
        pairs+=hits
        if last>top:
            print('maximum extra so far',last,'at',a)
            top=last
    print('checked',n,'cases,',pairs,'pairs from both starting layers')
if __name__=='__main__':
    assert __debug__
    main()
