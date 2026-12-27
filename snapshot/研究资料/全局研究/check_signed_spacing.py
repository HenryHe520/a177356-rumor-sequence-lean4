"""Exhaust the small signed trees at sampled layers. Check every nearby pair."""
from random import Random
from collections import Counter
from pathlib import Path
R=Random(62026)

def tree(n,h,letters,last,limit):
    nodes=[((last,),(),0)]
    for m in range(n+h,n,-1):
        a=letters[m-n-1]
        new=[]
        for d,b,k in nodes:
            for s in (-1,0,1):
                x=d[0]+m*s-a
                if x%2 or abs(x)>=2*(m-1):continue
                x//=2
                l=k+((x<0)!=(d[0]<0))
                if l<=limit:
                    new.append(((x,)+d,(s,)+b,l))
        nodes=new
    for d,b,_ in nodes:
        if d[0]>=0:
            assert all(x+(v<0) in (0,1) for x,v in zip(b,d))
            yield d,b

def signed_word(u,n,idx):
    v=0
    w=0
    for j,x in enumerate(u[idx:]):
        v=2*v+x
        w=2*w+(n+idx+j+1)*x
    return v,w

def inspect(n,h,x,y,letters,L,count):
    a,b=x
    c,d=y
    r=(a[0]-c[0])%n
    if not r:
        count['same']+=1
        v=next(i for i in range(1,h+1) if a[i]!=c[i])
        if a[v]>c[v]:a,c,b,d=c,a,d,b
        assert a[v]-c[v]==-(n+v)
        p=v+1
        D=2
    else:
        if r>n//2:
            a,c,b,d=c,a,d,b
            r=n-r
        assert r<=3
        count['near']+=1
        D,p=r,0
        if r==1 and a[0]-c[0]==1 and a[1]-c[1]==n+3:
            p=1
            D=2
            while a[p]-c[p]==n+p+2:p+=1
            assert a[p]-c[p]==2
            count['stall']+=1
    assert p+L<h
    zprev=0
    for j in range(L+1):
        i=p+j
        t=n+i
        eta,rem=divmod(D-a[i]+c[i],t)
        assert not rem and -1<=eta<=2 and 2*D>=1<<j and 4*D<t
        z=eta-(a[i]<0)+(c[i]<0)
        assert zprev<=z<=1
        zprev=z
        if j!=L:D=2*D+2*eta
    m=h-i
    U,W=signed_word(b,n,i)
    V,Z=signed_word(d,n,i)
    assert W-Z==(D-eta*t)<<m
    assert abs((U-V+(eta<<m))*t-(D<<m))<4<<m
    Q=1<<min(m,L+1)
    E=0
    for l in letters:E=2*E+l
    assert (W-E+a[-1])%Q==0 and (Z-E+c[-1])%Q==0

def run():
    total=Counter()
    for H in (8,10,12,14,16,19,22,26):
        c=Counter()
        for n in R.sample(range(1<<H,2<<H),64):
            if Path('pause_replay.flag').exists():return
            h=5*H//2
            for kind in (0,1):
                letters=([0]*h if not kind else [R.randrange(2) for _ in range(h)])
                last=0 if not kind else R.randrange(-10,11)
                seen={}
                before=c['same']+c['near']
                for x in tree(n,h,letters,last,2):
                    r=x[0][0]
                    c['paths']+=1
                    for k in range(-3,4):
                        for y in seen.get((r+k)%n,()):
                            inspect(n,h,x,y,letters,H-6,c)
                    seen.setdefault(r,[]).append(x)
                c['problematic samples']+=before<c['same']+c['near']
                c['samples']+=1
        print(H,dict(c),flush=True)
        total+=c
    print('total',dict(total),flush=True)

if __name__=='__main__':run()
