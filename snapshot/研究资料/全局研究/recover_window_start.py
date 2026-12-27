"""Recover a positive integer initial residue from selected A177356 quotient bits."""
from random import Random
from construct_window_controls import weight

def capped_maximum(m,c,bound,budget):
    """Largest numerical x <= bound with F_{c+m}(x) <= budget."""
    assert bound>=0 and budget>=0 and c>=0
    x=0
    for j in reversed(range(m)):
        top=x+(1<<j)
        z=(c+m-j)<<j
        if top<=bound and z<=budget:
            x=top
            budget-=z
    return x

def inverse_cell(p,c,r,lo,hi):
    """Find grid interval sent into (r-hi/2^p, r-lo/2^p) by V_c."""
    N=1<<p
    u=(r<<p)-hi
    v=(r<<p)-lo
    D=c+p+2
    assert 0<=u<v<=(c+2)*N
    if v-u<=3*D:
        return None
    # Smallest y whose grid height is >= v-D, using bitwise complementation.
    total=((c+2)<<p)-D
    y=N-1-capped_maximum(p,c,N-1,total-(v-D))
    if y==0:return None
    x=capped_maximum(p,c,y-1,u)
    if x+1>=y:return None
    assert (y-x)*(c+p)>=v-D-u
    return x+1,y

def observe(n,b,l,h,delta,start):
    L=n-b*l-h
    S=(1<<n)+(1<<l)+delta-L
    assert l<=L and start>=1 and start<=S
    z=start
    m=S
    word=0
    for i in range(b+1):
        for j in range((n-l) if i else 0):
            if z<=2:return None
            m+=1
            z=(2*z)%m
        for j in range((l if i else L)+(h if i==b else 0)):
            if z<=2:return None
            m+=1
            bit,z=divmod(2*z,m)
            word=(word<<1)+bit
    return word if z>2 else None

def recover(n,b,l,h,delta,word,k=None,t=None):
    """Return a verified preimage when found. Does not certify uniqueness."""
    L=n-b*l-h
    a=(1<<l)+delta
    S=(1<<n)+a-L
    if k is None:
        k=max(1,min(l//3,max(2,(l-(b*b*n+b*abs(delta)).bit_length())//2)))
    if t is None:
        t=max(1,k//3)
    assert 0<=word<1<<n and l<=L and 1<=t<=k<l and a>=k
    p=3*n
    d=l-k
    H=h+k
    v=word&((1<<H)-1)
    lo=max(0,(v<<(p-H))-(1<<(p-H-t)))
    hi=min(1<<p,((v+1)<<(p-H))+(1<<(p-H-t)))
    for i in reversed(range(b)):
        x=(word>>(h+(b-i)*l+k))&((1<<d)-1)
        e=(word>>(h+(b-i)*l))&((1<<k)-1)
        u=(word>>(h+(b-i-1)*l+k))&((1<<d)-1)
        c=a-k+i*n
        r=(e<<d)+((weight(x)-c*x-u)%(1<<d))
        if not 1<=r<=c+2:return None
        ans=inverse_cell(p,c,r,lo,hi)
        if ans is None:return None
        lo,hi=ans
    prefix=word>>(n-(L-k))
    left=(prefix<<p)+lo
    right=(prefix<<p)+hi
    den=1<<(p+L-k)
    if (right-left)*S<=den:
        return None
    small=(S*left)//den
    for candidate in range(max(1,small),min(S,small+5)+1):
        if observe(n,b,l,h,delta,candidate)==word:
            return candidate
    return None

def test_inverse():
    rng=Random(177356)
    count=0
    for p in range(4,12):
        for c in [0,1,p,2*p,p**2]:
            F=[(c+p)*x-weight(x) for x in range(1<<p)]
            for _ in range(50):
                limit=rng.randrange(1<<p)
                budget=rng.randrange((c+2)<<p)
                direct=max(i for i in range(limit+1) if F[i]<=budget)
                assert capped_maximum(p,c,limit,budget)==direct
                u,v=sorted(rng.sample(range((1<<p)+1),2))
                r=rng.randint(1,c+2)
                ans=inverse_cell(p,c,r,u,v)
                if ans is not None:
                    left,right=ans
                    assert all((r<<p)-v<=F[i]<=((r<<p)-u)-(c+p+2) for i in range(left,right))
                    count+=1
    print("grid maxima 2000; nonempty inverse cells checked",count)

def samples():
    rng=Random(177357)
    for n,b,h,delta,N in [(64,1,0,0,800),(96,2,0,0,800),(160,3,0,2,500),
                           (256,5,6,0,300),(512,9,12,-1,120),(1024,15,0,0,40)]:
        l=(n-h)//(b+1)
        S=(1<<n)+(1<<l)+delta-(n-b*l-h)
        total=right=wrong=forwardfail=0
        for _ in range(N):
            z=rng.randint(1,S)
            word=observe(n,b,l,h,delta,z)
            if word is None:
                forwardfail+=1
                continue
            got=recover(n,b,l,h,delta,word)
            total+=got is not None
            right+=got==z
            wrong+=got is not None and got!=z
        print(f"n={n}, b={b}, l={l}, h={h}, delta={delta}, sampled={N}, original={right}, other_valid={wrong}, no_return={N-total-forwardfail}, path_failed={forwardfail}",flush=True)
if __name__=="__main__":
    test_inverse()
    samples()
