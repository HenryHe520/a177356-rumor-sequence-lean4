"""Direct tests of first hits near P*2^k/q. No floating point."""
from math import gcd


def W(u):
    s=0
    while u:
        b=u&-u
        s+=(b.bit_length()-1)*b
        u-=b
    return s


def first(m,x,T):
    z=x
    for r in range(1,T+1):
        z=2*z%(m+r)
        if z==0:
            return r
    return None


def prediction(P,q,k,m,y,t):
    B=1<<k
    for j in range(t):
        n=q*(m+(j+1)*k)-P*B
        if n<0 or n>=q*k:
            continue
        z=y
        for i in range(j+1):
            if z<=0 or z%P:
                break
            A=q*(z//P)
            if A>=B:
                break
            z=((j-i)*k*A-n*(A//q))+W(A)
            if i==j and not z:
                return (j+1)*k-((A&-A).bit_length()-1)
    return None


def sweep():
    checked=steps=0
    cases=[(1,1),(1,3),(5,3),(3,1),(21,1),(1,5),(1,7),(3,5),(3,7),(1,9)]
    t=3
    hits=[0]*t
    for k in (45,49,52,64,70,72,75,89):
        for P,q in cases:
            M0=(P<<k)//q
            assert gcd(P,q)==1
            for y in sorted(set([1,2,3,P,2*P,3*P,5*P,7])):
                J=set()
                for d in range(-t*k-4,6):
                    m=M0+d
                    b=first(m,y,t*k)
                    a=prediction(P,q,k,m,y,t)
                    assert a==b,(P,q,k,d,y,a,b)
                    checked+=1
                    steps+=b or t*k
                    if a is not None:
                        j=(a-1)//k
                        hits[j]+=1
                        assert j not in J
                        J.add(j)
    print("checked",checked,"starts",steps,"physical iterations")
    print("first hits by block",hits)


def families():
    for l in (4,6,8,10,12):
        k=(1<<l)+l+2
        s=((1<<k)+8)//3
        m=s-2*k+l
        a=prediction(1,3,k,m,1,2)
        assert first(m,1,2*k)==a==2*k-l
        print("one-third family l,k,wait,3s-2^k",l,k,a,3*(m+a)-(1<<k))
    for k in (35,227):
        P,q=1,7
        B=1<<k
        for n in range(200):
            if (B+n)%q:
                continue
            m=(B+n)//q-2*k
            a=prediction(P,q,k,m,1,2)
            if a:
                print("one-seventh k,wait,7s-2^k",k,a,7*(m+a)-B)
                assert first(m,1,2*k)==a


if __name__=="__main__":
    sweep()
    families()
