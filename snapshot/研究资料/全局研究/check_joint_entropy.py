"""Arithmetic and finite combinatorial checks for the entropy argument."""
from check_exit_cost import rho
from fractions import Fraction as F
from math import gcd
from random import Random
from itertools import product
from pathlib import Path
import re

def inner_word(s,z,size,high):
    # At the two ambiguous comparisons the inner condition permits two lifts.
    a=v=0
    for j in range(1,size+1):
        r=s+j
        bit=int(2*z>=r+(1 if high else 2))
        z=2*z-r*bit
        assert 1<=z<=r+1
        a=2*a+bit
        v=2*v+j*bit
    return a,v,z

def near():
    rng=Random(293)
    n=47
    X=1<<n
    count=dyadic=long_count=changed=0
    for rep in range(6400):
        q=(1<<rng.randrange(0,11)) if rep%4==0 else rng.randrange(3,200)
        p=rng.randrange(q+1)
        if gcd(p,q)!=1: continue
        s=rng.randrange(X,2*X)
        y=F(p,q)
        # approach p/q on either side within about 16/(q X)
        side=(-1 if (p==q or (p!=0 and rng.randrange(2))) else 1)
        isdy=not(q&(q-1))
        v=rho(p%q,q)+(F(2,q) if isdy and side<0 else 0)
        nearest=round(q*v)+rng.randrange(1,17)*side
        d=s+( -nearest*pow(p,-1,q)-s)%q
        z=(p*d+nearest)//q
        if not 1<=z<=d+1: continue
        D=q*z-p*d-q*v
        u=n-8
        ell=n+16
        U,W,zf=inner_word(d,z,ell,rep%3)
        if isdy:
            left=(U*q < (p<<ell))
            changed+=int(left!=(side<0))
            side=-1 if left else 1
            v=rho(p%q,q)+(F(2,q) if left else 0)
            D=q*z-p*d-q*v
        x0=F(U,1<<ell)
        assert U>>(ell-u)==(p<<u)//q-int(isdy and side<0)
        assert abs(D-(q*x0-p)*(d+u))<=q*(F(2,1<<u)+F(d+u,1<<ell))
        G=D-q*(F(W,1<<ell)-v)+q*ell*(x0-y)
        assert (y+G/(q*(d+ell))-x0)*(1<<ell)==F(zf,d+ell)
        if isdy:
            assert D.denominator==1 and D
            dyadic+=1
        count+=1
        # homogeneous page, direct nearest integer pair
        e=q*z-p*d
        assert F(z,d)==y+F(e,q*d)
        long_count+=int(gcd(z,d)==1 and e!=0)
    print("affine, dyadic, reduced homogeneous",count,dyadic,long_count)
    print("dyadic cases where actual side differs from proposed",changed)

def finite():
    rng=Random(294)
    tests=0
    for i in range(2500):
        L=rng.randrange(9,19)
        pts=sorted(set(rng.randrange(1<<L) for _ in range(30)))
        a,b=sorted(rng.sample(range(1,L),2))
        ab=[0,a,b,L]
        def cut(y,i,j):
            return (y>>(L-j))% (1<<(j-i))
        pools=[{cut(y,i,j) for y in pts} for i,j in zip(ab,ab[1:])]
        tbl=1
        for z in pools: tbl*=len(z)
        assert tbl>=len(pts)
        m,n=sorted(rng.sample(range(L+1),2))
        for y in pts[:5]:
            count=1
            for (u,v),z in zip(zip(ab,ab[1:]),pools):
                p,q=max(m,u),min(n,v)
                if p>=q:
                    count*=len(z)
                else:
                    count*=sum(cut(r<<(L-v),p,q)==cut(y,p,q) for r in z)
            left=right=1
            for (u,v),z in zip(zip(ab,ab[1:]),pools):
                if u<m:
                    left*=len({cut(r<<(L-v),u,min(v,m)) for r in z})
                if v>n:
                    right*=len({cut(r<<(L-v),max(u,n),v) for r in z})
            assert 1<=count<=left*right
            tests+=1
    print("product-table substring upper bounds",tests)
    chains=0
    for g in product(range(-2,3), repeat=6):
        if sum(g)!=0: continue
        f=[0]
        for a in g: f.append(f[-1]+a)
        peak=max(f)
        for j in range(1,6):
            if f[j]>max(f[:j]) and f[j]==f[j-1]+2:
                r=j
                while r<6 and f[r+1]==f[r]+2: r+=1
                assert f[r]==max(f[:r+1])
                assert r==6 or f[r+1]<f[r]+2
                chains+=1
    print("maximal increasing intervals",chains)

def links():
    fields=[]
    for name in ("重复商字离开有理数后","半比特时的振幅界","几乎满字数时任意","把最高点换成一整段","任意整数内点轨道的经验熵率"):
        path,=Path().glob(name+"*.md")
        data=path.read_text(encoding="utf-8")
        for link in re.findall(r"\]\(([^)\n]+?)\)",data):
            if link.startswith("https://"): continue
            fields.append(link)
            assert Path(link.split("#")[0]).is_file(),(path,link)
    print("local links, distinct",len(fields),len(set(fields)))
if __name__=="__main__":
    near()
    finite()
    links()
