"""Verify the affine exponential subsequences with exact residue counts."""
from fractions import Fraction as F
from math import gcd, lcm, prod
from collections import Counter


def nu(x,p):
    if x==0:return 10**9
    a,b=F(x).as_integer_ratio()
    def v(x):
        j=0
        while x%p==0:
            j+=1
            x//=p
        return j
    return v(a)-v(b)


def factors(n):
    p=2
    r=[]
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0:n//=p
        p+=1
    if n>1:r.append(n)
    return r


def prep(u,R,w):
    D=u.denominator
    assert pow(2,R,D)==1%D
    largest=max(factors(2*w*D))
    small=[j for j in range(3,largest+1,2) if factors(j)==[j]]
    L=lcm(*(p-1 for p in small))
    Q=prod(small)
    C=1 << (L*R)
    v=w*L
    base=u*(C**Q-1)/Q
    picks={}
    r=0
    for p in small:
        lim=nu(u*(C-1),p)+nu(C-1,p)
        picks[p]=int(nu(base-v,p)>lim)
        m=Q//p
        r+=m*pow(m,-1,p)*picks[p]
    r%=Q
    while nu(u,2)+r*L*R<nu(v,2):r+=Q
    M=Q*2**nu(v,2)
    for p in small:
        # Use modular powers to compute the valuation after the shift.
        lim=nu(u*(C-1),p)+nu(C-1,p)
        B=p**(lim+1)
        g=(base.numerator*pow(base.denominator,-1,B)*pow(C,r,B)-v)%B
        assert g!=0
        M*=p**nu(g,p)
    return largest,r*L,Q*L,M,any(picks.values())


def verify(u,R,w,full=False):
    largest,r,K,M,correction=prep(u,R,w)
    A=u.numerator
    D=u.denominator
    cases=0
    mods=list(range(1,42))+[48,63,64,75,81,99,100,105,121,125,128,143,169,175,187,225,300,385,512]
    if full:mods.extend([625,729,1001,1155,1386])
    for m in mods:
        H=m*prod(p-1 for p in factors(m) if p>largest)
        mod=m*M*D
        y0=pow(2,r*R,mod)
        step=pow(2,K*R,mod)
        j=nu(m,2)
        z=y0*pow(step,j,mod)%mod
        cnt=Counter()
        for i in range(j,j+H):
            y=(A*(z-y0)-D*w*K*i)%mod
            assert y%(M*D)==0
            cnt[y//(M*D)]+=1
            z=z*step%mod
        assert len(cnt)==m and set(cnt.values())=={H//m}
        cases+=H
    return cases,correction,r,K,M


if __name__=='__main__':
    count=n=adj=0
    for R,w,D in ((1,1,1),(2,1,3),(2,2,3),(3,3,7),(4,4,5),
                  (6,6,9),(4,12,3),(6,18,7),(8,4,15),(12,6,13)):
        for a in range(1,7):
            u=F(a,D)
            if D==13 and a>1:break
            result=verify(u,R,w,a==1 and R<=4)
            i,cor,r,K,M=result
            count+=i
            n+=1
            adj+=int(cor)
            if a==1 or cor:
                print('u,R,w',u,R,w,'j0,K,M',r,K,M,'shift',int(cor),'checked',i,flush=True)
    print('families',n,'needed prime shift',adj,'terms',count)
