"""One-block identities for arbitrary signed digit choices, checked by integers."""
from itertools import product
from collections import Counter
from random import Random

def decompose(Y,V,s,b,D,exact=False):
    Q=1<<b
    assert (Y-D)%Q==0 and abs(D)<Q
    l=abs(D).bit_length()
    if not D:
        assert V%Q==0
        if exact:assert V==0
        return 0,0
    f=1 if D>0 else -1
    diff=f*(s*D-V)
    candidates=[0]+[1<<p for p in range(l+1,b+1)]
    for P in candidates:
        R=diff-P
        if not exact:R=(R+Q//2)%Q-Q//2
        if abs(R)<=(l+8)*abs(D):
            assert (s*D-V-f*(P+R))%Q==0
            if exact:assert s*D-V==f*(P+R)
            return f*P,f*R
    raise AssertionError((Y,V,s,b,D))

def all_words(stats):
    for b in range(1,10):
        Q=1<<b
        for digits in product((-1,0,1),repeat=b):
            Y=sum(t<<j for j,t in enumerate(digits))
            W=sum((t*j)<<j for j,t in enumerate(digits))
            for s in (b,5*b+1):
                for D in set([Y%Q,-((-Y)%Q)]):
                    decompose(Y,s*Y-W,s,b,D)
                    stats["low"]+=1
                decompose(Y,s*Y-W,s,b,Y,True)
                stats["whole"]+=1

def block(N,H,i,a,x,random):
    Y=V=0
    s=i*H+a
    for j in range(H-1,-1,-1):
        m=N+s-j
        t=2*x
        if not t:v=0
        elif abs(t)>=m or random.randrange(2):
            v=1 if t>0 else -1
        else:v=0
        x=t-m*v
        assert abs(x)<m
        Y+=v<<j
        V+=((s-j)*v)<<j
    return x,Y,V

def simulate(H,a,r,upper,k,rng,stats):
    N=1<<H
    start=N+a-r if upper else r
    x=start
    w=H+a
    for i in range(1,k+1):
        y,Y,V=block(N,H,i,a,x,rng)
        e=x-Y
        assert y==N*e-V
        assert abs(V-((i-1)*H+a)*Y)<2*N
        assert abs(e*(N+(i-1)*H+a)-((i-1)*H+a)*x)<4*(N+(i-1)*H+a)
        if i==1:
            if upper:
                D=N-Y
                assert D>0 and abs(D-r)<=4
                small=V-(a+2)*N+w*D+2
                assert 0<=small<=(D-1)*D.bit_length()
                pred=w*(r+2)+2-small
                large=D-r-2
            else:
                assert Y>=0 and abs(Y-r)<=4
                P,R=decompose(Y,V,w,H,Y,True)
                assert 0<=P<=N
                large=e
                pred=P-w*r+R
                if P==N:
                    stats["top_power"]+=1
        if i==2:
            if upper:
                assert abs(Y-large*N-pred)<=6
            else:
                assert abs((Y-large*N-pred)*N+w*P)<=6*N
            stats["seams"]+=1
        if i>=2:
            b=H if i==2 else bnext
            if i==2:
                b=min(H,96)
                D=(Y+(1<<(b-1)))%(1<<b)-(1<<(b-1))
                # Move the cut if the first visible extra power is too high.
                if abs(D).bit_length()>b//2:
                    b//=2
                    D=(Y+(1<<(b-1)))%(1<<b)-(1<<(b-1))
            else:
                D0=Dn-e
                assert D0%(1<<b)==Y%(1<<b)
                D=(D0+(1<<(b-1)))%(1<<b)-(1<<(b-1))
            P,R=decompose(Y,V,i*H+a,b,D)
            cut=(b+abs(D).bit_length())//2
            if abs(P)>=1<<cut:
                bnext=cut
                P=0
                stats["drop"]+=1
            else:
                bnext=b
                if P:stats["keep"]+=1
            Dn=-(i*H+a)*D+P+R
            assert (Dn-y)%(1<<bnext)==0
            stats["blocks"]+=1
        x=y

if __name__=="__main__":
    stats=Counter()
    all_words(stats)
    for s in (96,177,512):
        for sign in (-1,1):
            for j in range(10,29):
                # +1 followed by j-1 copies of -1 has value 1.
                y=sign
                V=sign*(s+2-(1<<j))
                P,R=decompose(y,V,s,64,y)
                assert P==sign*(1<<j) and R==-2*sign and abs(P)<1<<32
                stats["forced_keep"]+=1
    rng=Random(183)
    for H in (64,128,256,512):
        for a in (-11,-2,0,1,8,15):
            for r in (1,2,3,4,7,15,81,500):
                for upper in (False,True):
                    for _ in range(3):
                        simulate(H,a,r,upper,6,rng,stats)
    print(dict(stats))
