"""Support near both sides of a multiple of 2^(h-a), and all equality starts."""
from collections import Counter
from check_free_positions import W
from check_gap_bijection import down


def carries(h):
    X=[0,1]
    for a in range(1,h):
        X=[y for x in X for y in (x,x+(1<<a)) if not W(y)% (2<<a)]
    return X


def table(a):
    qmap={}
    for x in carries(a):
        if x&1:
            qmap[W(x)>>a]=x-1
    labels=set()
    for q in range(a-1):
        r=q
        for s in range(a-1,1,-1):
            r=r*2%s
            if r>s-2:break
        else:labels.add(q)
    assert set(qmap)==labels
    seen={}
    for r in range(1,(1<<a)-a+1):
        x=0;z=r
        for s in range((1<<a)-a+1,(1<<a)+1):
            b,z=divmod(2*z,s)
            x=2*x+b
            if z==0:break
        if s==1<<a and z==0:
            assert x&1 and x>=r and x-r not in seen
            seen[x-r]=x-1
    assert seen==qmap
    return qmap


def actual(h,a,q):
    S=q<<h
    m=S+h-a
    success=set()
    for r in range(1,S-h+1):
        z=r
        for s in range(S-h+1,m+1):
            z=2*z%s
            if not z:break
        if not z:continue
        assert min(z,m+2-z)>=h-a+2
        if min(z,m+2-z)==h-a+2:success.add(r)
    return success

def rootset(h,a,q,words,Q):
    S=q<<h;t=S-h
    P=1<<(h-a)
    b=q%P
    r=min(b,P-b)
    low=set();both=set()
    if not r:
        use=words
    elif r in Q:
        u=Q[r]
        use=[x+d for x in words if not x%4 and not x%(1<<a) for d in (u,u+1)]
        if b!=r:
            use=[(1<<h)-3-x for x in use]
    else:use=[]
    for x in use:
        p=(q<<a)+S*x-W(x)
        assert not p%(1<<h)
        z=p>>h
        low.add(z);both.add(z)
        if ((q&(q-1)) or q<<a>1<<h or x%((q<<a)//2)):
            both.add(t+2-z)
    return low,both

def suite():
    from functools import lru_cache
    Q=lru_cache(None)(table)
    n=0;cases=0;cells=0
    for h in range(5,20):
        marks,high,inside=down(h)
        words=carries(h)
        C=marks[2]
        assert len(words)==4*C
        counts=Counter(W(x)%(1<<h) for x in range(1<<h))
        limit=2
        for a in range(3,h):
            P=1<<(h-a)
            if P<2*a or inside[a] or any(((1 if k%2 else 2)<<(k-a))<a for k in marks if k>=a):continue
            limit=a
            qmap=Q(a)
            assert len([x for x in words if not x%(1<<a)])==C
            for q in [P]+list(range(1,a))+list(range(P-a+1,P))+list(range(P+1,P+a)):
                cells+=1
                low,both=rootset(h,a,q,words,qmap)
                b=q%P;u=min(b,P-b)
                expected=4*C if b==0 else 2*C*int(u in qmap)
                loss=(1+h%2 if q==P else C if (q,a)==(1,3) else 0)
                assert len(low)==expected==counts[(q<<a)%(1<<h)]
                assert len(both)==2*expected-loss
                if (q<<h)<=40000:
                    cases+=1;n+=(q<<h)-h
                    assert both==actual(h,a,q)
        print(h,C,limit,flush=True)
    print("checked",cells,"cases",cases,"roots",n,flush=True)
if __name__=="__main__":suite()
