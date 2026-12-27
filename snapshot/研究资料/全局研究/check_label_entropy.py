"""Full binary-period checks. No independent-column assumption for exact entropy."""
import math
import numpy as np


def freq(word):
    return np.unique(word,return_counts=True)


def stats(counts,scale):
    p=counts.astype(np.float64)/scale
    info=-np.log(p)
    h=float(p@info)
    v=float(p@(info-h)**2)
    return h,v


def table(H,m,word,front,tag):
    n=2**H
    msk=(1<<m)-1
    z=np.arange(n,dtype=np.uint64)
    u,c=freq(word)
    h,v=stats(c,n)
    pair=(word<<m)|(z&msk)
    p,d=freq(pair)
    h2,v2=stats(d,n)
    hc=h2-m*math.log(2)
    assert -1e-8<=hc<=h+1e-8 and h-hc<=m*math.log(2)+1e-8
    pri=p & msk
    f=p>>m
    z0,zc=freq(pair>>m)
    assert np.array_equal(z0,u)
    # Check conditional probability, information density and Kraft upper code.
    coeff=d/n
    pi=np.zeros(len(f),float)
    marginal=np.zeros(H)
    for i in range(1,H+1):
        hits=f>>(i-1)&1
        marginal[i-1]=coeff@hits
        if i<=m:
            # These positions are already determined by the prefix.
            assert np.array_equal(hits,word[pri]>>(i-1)&1)
        else:
            b=front[(pri+i)&msk]
            assert not np.any((hits!=0)&(b==0))
            q=min(.5,m/i)
            pi+=np.where(b>0,np.where(hits,-math.log(q),-math.log(1-q)),0.)
    assert hc<=coeff@pi+1e-9
    r=marginal[(marginal>0)&(marginal<1)]
    assert h <= -sum(r*np.log(r)+(1-r)*np.log(1-r))+1e-8
    # Conditional law of the late positions, including their individual labels.
    late=(word>>(2*m-1)<<m)|(z&msk)
    late,d=freq(late)
    pri=late&msk
    f=late>>m
    prob=np.full(len(d),2.**(-m))
    for i in range(2*m,H+1):
        b=front[(pri+i)&msk]
        q=np.exp((-4./(i-m))*b)
        prob*=np.where((f>>(i-2*m))&1,1-q,q)
    tv=1-np.minimum(d/n,prob).sum()
    print("%s %2d %2d %7d %8d %.7f %.7f %.7f %.7f %.7f %.7f"%
          (tag,H,m,n,len(u),h,math.sqrt(v),hc,math.sqrt(v2),h-hc,tv),flush=True)


def main():
    print("kind H m phases patterns entropy sigma cond_entropy cond_sigma info late_TV")
    w=np.zeros(1,dtype=np.int64)
    pos=np.array([0],dtype=np.uint64)
    unit=pos.copy()
    for h in range(1,22):
        n=2**h
        w=np.concatenate((w,w+((h-1)<<(h-1))))
        y=np.fromiter((pow(x,-1,n) for x in range(1,n,2)),np.int64,n//2)
        target=(w[1::2]*y)%n
        a=np.bincount(target,minlength=n)
        if h>=2:
            assert np.array_equal(a[:n//2]+a[n//2:],2*prev)
        if h<=9:
            for s in range(n):
                assert a[s]==sum((s*x-w[x])%n==0 for x in range(1,n,2))
        b=np.roll(a,-h)
        pos=np.tile(pos,2)+((b>0).astype(np.uint64)<<(h-1))
        # Moving target 2^(i-1) changes only the leading bit of the phase.
        if h!=1:
            unit=np.tile(unit,2)+((np.roll(b,n//2)>0).astype(np.uint64)<<(h-1))
        else:
            unit=np.tile(unit,2)
        if h<=6:
            lows[h]=a.copy()
        if h in (8,12,16,19,21):
            for m in (3,5) if h>=12 else (3,):
                table(h,m,pos,lows[m],"zero")
                table(h,m,unit,lows[m],"unit")
        prev=a


if __name__=="__main__":
    lows={}
    main()
