"""Verify the two-flag entropy sieve by direct finite dual-number congruence."""
from math import gcd
from collections import Counter
def val(a):
    if not a: return 1000
    return (a&-a).bit_length()-1
def data(a,b):
    if not a%2:a,b=b,a
    e=val(b)
    if e%2:return None
    u=b>>e
    if ((e+1)*u-a)%4:u=-u
    s=val(u-a)
    if s>=1000 or (e-s*(1<<s))%(2<<s):return None
    w=(u-a)>>s
    chi=(s*w+(e>>s)*u)//2
    eta=1 if (w+2*chi-a)%4==0 else -1
    k=val(w-eta*a)
    kp=val(w-eta*u)
    bad1=(2*chi+k*(w-eta*a))%(2<<k)
    bad2=(s*w+(e>>s)*a+kp*(w-eta*u))%(2<<kp)
    return (a,u,e,s,eta,k,kp,bool(bad1),bool(bad2))


def ratios(a,b):
    row=data(a,b)
    return 0 if row is None else 1+int(row[-2])+2*int(row[-1])


def leading_two(pair):
    a,b=pair
    if a==b==0: return False
    while (a-2*b)%4==0:
        a,b=a//2,(2*b-a)//4
    return (a-2*b)%4==2


def census():
    from fractions import Fraction as Q
    # phi < 16181/10000 by direct evaluation of the polynomial.
    c=Q(16181,10000)
    assert c*c>c+1 and c**43 < 2**30
    assert 50**50<2**30*7**7*43**43
    totals=Counter()
    checked=0
    for x in range(1,501):
        for y in range(x+1,501):
            if gcd(x,y)!=1:continue
            row=data(x,y)
            totals[ratios(x,y)]+=1
            if row is None:continue
            a,u,e,s,eta,k,kp,f,g=row
            def divT(p,q):
                assert (p-2*q)%4==0
                return p//2,(2*q-p)//4
            p,q=u-a,-u*(e//2)
            for _ in range(s):p,q=divT(p,q)
            p,q=p*eta,q*eta
            assert (p-2*q-a)%4==0
            assert leading_two((p-a,q))==f
            assert leading_two((p-u,q+p*(e//2)))==g
            checked+=1
    print("primitive pairs up to 500: 0 previously out, 1 pass, 2 X, 3 Y, 4 both")
    print(dict(sorted(totals.items())),"division checks",checked)
    for k in range(4,205,8):
        for a in range(1,128,2):
            assert ratios(a,a+(1 << k))==4
    assert ratios(3,4)==1


def check_tree(x,y,n,cnt):
    from collections import defaultdict
    a,u,e,s,eta,k,kp,f,g=data(x,y)
    if s>=n:return
    N=1<<n
    m=n-s
    M=1<<m
    W=[sum(i << i for i in range(n) if z >> i&1) for z in range(N)]
    groups=defaultdict(dict)
    for X in range(N):
        for Y in range(N):
            key=((a*Y-u*X)%N,(a*(W[Y]-n*Y)-u*(W[X]-(n+e)*X))%(2*N))
            rec=(X%M,Y%M)
            A=tuple(eta*(((Y>>(s+i))&1)-((X>>(s+i))&1)) for i in range(m))
            assert groups[key].setdefault(rec,A)==A
    for leaves in groups.values():
        codes=[{},{}]
        branch={}
        for X,Y in leaves:
            for i in range(m):
                t=(i,X%(1 << i))
                branch[t]=branch.get(t,0)|(1 << ((X>>i)&1))
        cnt["trees"]+=1
        for (X,Y),A in leaves.items():
            F=K=0
            bx=by=0
            for i,ai in enumerate(A):
                if branch[i,X%(1 << i)]==3:
                    F+=1
                    K+=bool(ai)
                bx|=int(ai-((X>>i)&1) in (-2,1))<<i
                by|=int(ai-((Y>>i)&1) in (-2,1))<<i
            assert F+K+bx.bit_count()+by.bit_count()<=m+s
            cnt["leaves"]+=1
            cnt["branches on paths"]+=F
            for j,(B,on,h) in enumerate([(bx,f,k),(by,g,kp)]):
                if on and h<m:
                    v=X%(1 << (m-h))
                    assert codes[j].setdefault(B,v)==v
                    cnt["flag decoding"]+=1


if __name__=="__main__":
    census()
    cnt=Counter()
    for j in [1,2,3,4]:
        examples=[(x,y) for y in range(2,50) for x in range(1,y)
                  if gcd(x,y)==1 and ratios(x,y)==j]
        for x,y in examples[:12]:
            check_tree(x,y,7,cnt)
    print(dict(cnt))
    print("all checks passed")
