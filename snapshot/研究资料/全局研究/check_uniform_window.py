def balance(n,d,K):
    eps=1-(n&1)
    m=1<<(d+K)
    ones=(1<<m)-1
    S=1
    for j in range(1,d+1):
        a=((n+j)<<(d-j))%m
        S |= ((S<<a)&ones)|(S>>(m-a))
    a=1<<(d+eps)
    return S==(((S<<a)&ones)|(S>>(m-a)))
def exact(n,d,K):
    return all(any((n+j)%(2<<(j+a))==1<<(j+a)
                 for j in range(1,d+1))
                 for a in range(1-(n&1),K))

from collections import Counter,defaultdict
def direct(n,d,K):
    M=1<<(d+K)
    S=[0]
    for j in range(1,d+1):
        S+=[(i+((n+j)<<(d-j)))%M for i in S]
    f=Counter(S)
    return all(f[i]==f[(i+(1<<(d+1-(n&1))))%M] for i in f)
def checks():
    nc=ne=0
    for K in range(1,6):
        first=first2=None
        for d in range(15-K):
            for n in range(1<<(d+K)):
                a=exact(n,d,K)
                b=balance(n,d,K)
                assert b or not a
                if d+K<=10:
                    assert direct(n,d,K)==a
                    ne+=1
                nc+=1
                if a and first is None:first=d,n
                if b and not a and first2 is None:first2=d,n
        print('K',K,'first exact',first,'first support only',first2)
    print('support tests',nc,'direct multiset checks',ne)
def delta(groups):
    if not groups:return 0
    size=len(next(iter(groups.values())))
    s=0
    for i in range(size):
        for j in range(i):
            a=b=0
            for row in groups.values():
                v=row[i]-row[j]
                if v>=0:a+=v
                else:b-=v
            s=max(a,b,s)
    return s
def ordinary(t,k,Q,h):
    assert t>=3<<h
    n=t+k
    m=t+h
    B=(1<<k)*Q
    groups=defaultdict(lambda:[0]*B)
    for x in range(t):
        z=x
        p=0
        for j in range(1,h+1):
            b,z=divmod(z+z,t+j)
            if j<=k:p=p+p+b
        groups[z][Q*p+x%Q]+=1
    uneven={m+2-z:row for z,row in groups.items() if max(row)>min(row)}
    ok=Q&(Q-1)==0 and exact(n,h-k,k+Q.bit_length()-1)
    val=delta(uneven)
    if ok:
        assert all(g&(g-1)==0 and 4<=g<=2<<h for g in uneven)
        assert val<1<<h
        fake=defaultdict(lambda:[0]*B)
        for l in range(h):
            g=2<<(h-l)
            for a in range(1<<l):
                y=t+l
                for j in range(l,0,-1):
                    f=y+((a>>(l-j))&1)*(t+j)
                    if f%2:break
                    y=f//2
                else:
                    prefix=(((a+1)<<(h-l))-1)>>(h-k)
                    fake[g][prefix*Q+y%Q]+=1
        assert delta(fake)==val
        if m%(1<<(h+Q.bit_length()-2))==0 and h>1:
            loss=descent(h,k,Q.bit_length()-1)
            assert {2<<r:v for r,v in loss.items()}==dict(fake)
        for g in set(uneven)|set(fake):
            assert len(set(a+b for a,b in zip(groups[m+2-g],fake[g])))==1
        print('deletions',sum(map(sum,fake.values())),'uneven g',sorted(uneven))
    else:
        assert val>=(m//((1<<h)*Q))-h
    print('t k Q h',t,k,Q,h,'exact',ok,'attained',len(groups),'uneven',len(uneven),'delta',val)

def descent(h,k,ell):
    n=1<<(k+ell)
    A=defaultdict(lambda:[0]*n)
    for x in range(h):
        y=x
        p=0
        r=h
        while y:
            r-=1
            bit,y=divmod(2*(y-1),r)
            if r>=h-k:p=2*p+(1-bit)
        if r>h-k:p=((p+1)<<(r-h+k))-1
        A[r][(p<<ell)+((x-h)%(1<<ell))]+=1
    return A
def verify_descent():
    for K,d in enumerate([0,2,10,4106],1):
        for k in range(1,K+1):
            ell=K-k
            h=d+k
            A=descent(h,k,ell)
            asserted=delta(A)
            uneven=sum(max(v)>min(v) for v in A.values())
            assert sum(map(sum,A.values()))==h
            print('descent h k ell',h,k,ell,'delta',asserted,'occupied',len(A),'uneven',uneven,'max',max(map(sum,A.values())))
            if k==4:
                for r,v in sorted(A.items()):print('r',r,'sum',sum(v),'loss',*v)

if __name__=='__main__':
    checks()
    verify_descent()
    for k in (1,2,3):
        t=(9<<13)-10-k-4096
        ordinary(t,k,1<<(3-k),10+k)
    ordinary((8<<13)+4083,3,1,12)
    for b in (4,16,64):
        ordinary((b<<10)+4,2,1,4)
        ordinary((b<<10)-5,2,1,4)
        ordinary((b<<10)+4,2,3,4)
