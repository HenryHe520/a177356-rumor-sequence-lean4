"""Exact rational checks. Periods are evaluated without floating point."""
from fractions import Fraction as F
from math import gcd
from collections import defaultdict, Counter

from check_information import w


def q_rho(p,q):
    # Sum the sequence (2^j p mod q)/2^j, using its exact eventual period.
    seen={}
    numerator=[0]
    x=p
    while x not in seen:
        seen[x]=len(seen)
        numerator.append((numerator[-1]<<1)+x)
        x=2*x%q
    h=seen[x]
    d=len(seen)-h
    return F(2*(numerator[-1]-numerator[h]),(1<<h)*((1<<d)-1))


def slopes(kmax):
    checked=total=0
    for k in range(kmax+1):
        R=1<<k
        small=0
        best=F(1,1)
        for q in range(R,2*R):
            for p in range(q):
                a,u=divmod(p*R,q)
                val=q_rho(p,q)
                assert R*val==R*k*p-q*w(a)+q_rho(u,q)
                assert val==p+q_rho(2*p%q,q)/2
                norm=abs(val-round(val))
                if gcd(p,q)==1:
                    assert (norm==0)==((q&(q-1))==0)
                if (p,q)==(3,9):
                    assert val==8  # A non-reduced denominator can absorb the odd factor.
                if norm<=F(1,R): small+=1
                if norm: best=min(best,norm)
                total+=1
        print('R',R,'count within 1/R',small,'min positive',best)
        if k>=2:
            H=2**max(1,k//3)
            bad=0
            for a in range(R):
                rel=any(min(u%R,(-u)%R)<H
                    for e in range(1-H,H) for f in range(1-H,H) if (e,f)!=(0,0)
                    for u in (e*a+f*w(a),))
                if rel:
                    bad+=1
                    continue
                # The product of the squared moduli of the three geometric
                # sums has total R*H^3 exactly at the origin.
                c=Counter((b+a*d+w(a)*e)%R for b in range(H) for d in range(H) for e in range(H))
                assert sum(v*v for v in c.values())==H**3
                checked+=1
            print('dual scale',H,'bad',bad,'good',R-bad)
    print('rational identities',total,'orthogonality',checked)


def data(t,r,N):
    D=(101*(N.bit_length()-1)+99)//100
    H=D+48
    stop=2*N+H
    z={t:r}
    term={}
    for m in range(t,stop):
        b=int(2*z[m]>=m+2)
        term[m]=b*(4*z[m]-m-3)
        z[m+1]=2*z[m]-(m+1)*b
    groups=defaultdict(list)
    near=defaultdict(list)
    mask=(1<<(2*D))-1
    total=flat=0
    for j in range(N,2*N):
        # Enclose s_j in [a/4^H,(a+upper)/4^H]; s_(j+H) <= (j+H+1)^2/(j+H).
        a=0
        for m in range(j,j+H): a=4*a+term[m]
        hi=j+H+4
        u=a>>(2*(H-D))
        assert u==((a+hi)>>(2*(H-D)))
        prefix=u&mask
        s=u>>(2*D)
        for i,previous in groups[prefix]:
            v=z[j]-z[i]
            d=j-i
            delta=v*v-d*(s-previous)
            assert delta>=0
            total+=1
            if delta: continue
            flat+=1
            f=F(v,d)
            q=f.denominator
            assert d%(q*q)==0
            short=q.bit_length()-1+3
            if short<=D:
                key=f,prefix>>(2*(D-short))
                assert all((j-m)%(q*q)==0 for m in near[key])
                near[key].append(j)
        groups[prefix].append((j,s))
    return total,flat


def exact_zero_case():
    # This is a single genuine orbit with no intermediate branch, not a pair
    # of independently selected states. N=32768 fixes D=16.
    i,r,j=39228,9231,40673
    D,H=16,64
    z=r
    for m in range(i+1,j+1):
        assert not m<=2*z<=m+2
        z=2*z%m
    assert z==9571
    assert F(z-r,j-i)==F(4,17)
    assert q_rho(4,17)==F(256,17)
    assert j-i==5*17**2
    vals=[]
    for m,v in [(i,r),(j,z)]:
        # The actual maximum lies between the best grid value and this
        # value plus (m+H+4)/4^H, using the restricted maximum formula.
        X=0
        for k in range(H):
            b=int(2*v>=m+k+2)
            X=4*X+b*(4*v-m-k-3)
            v=2*v-(m+k+1)*b
        X+=max(0,2*v-(m+H)-2)
        Y=X//4**(H-D)
        assert Y==(X+m+H+4)//4**(H-D)
        vals.append(divmod(Y,4**D))
    assert vals==[(2171,4231791443),(2251,4231791443)]
    assert (z-r)**2-(j-i)*(vals[1][0]-vals[0][0])==0
    print('one-orbit equality case',i,r,j,z,'D',D,'integer and prefix',vals)


if __name__=='__main__':
    slopes(7)
    out=[]
    for N in (128,256,512,1024,2048):
        arr=[data(t,r,N) for t in (4,7,12,17,24,33,47,59,77,100) for r in sorted({1,t//2,t-1,t})]
        counts=tuple(map(sum,zip(*arr)))
        print('N',N,'equal long prefix pairs / zero determinant',counts)
        out.extend(arr)
    print('trajectory samples',len(out),'pair tests',tuple(map(sum,zip(*out))))
    exact_zero_case()
    print('OK')
