"""Integer and finite-horizon checks of the simultaneous coalescence construction."""
from fractions import Fraction
from math import lcm, gcd
from random import Random
import itertools
import numpy as np


def W(x):
    assert x>=0
    w=0
    while x:
        d=x&-x
        w+=d*(d.bit_length()-1)
        x-=d
    return w


def odd(x):
    return x//(x&-x)


def check_w():
    cnt=0
    for B in range(1,15):
        q=(1<<B)-1
        for i in range(1,q+1):
            assert W(q*i)==B*(q+1)*i+q*(W(i-1)-2)
            assert W(i)-W(i-1)+2==2*(i&-i)
            cnt+=1
    print("digit pairs checked",cnt)


def design(rows,Q,t0,D):
    m=len(rows)
    assert len({(a,odd(b),i-(b&-b).bit_length()+1) for a,b,i in rows})==m
    base=lcm(*(a for a,b,i in rows))
    B=max((base*b//a).bit_length() for a,b,i in rows)
    H=B+1
    while True:
        C=base*(1+(((1<<B)-1)<<H))
        L=[C*b//a for a,b,i in rows]
        if len({(a,i-Fraction(W(l),l)) for (a,b,i),l in zip(rows,L)})==m:break
        H+=1
        assert H<100
    l=12+base.bit_length()
    x0=Fraction(base,1<<l)
    steps=[]
    ds=[]
    right=l
    for u,(a,b,i) in enumerate(rows):
        S=odd(b*Q)
        P=max(L).bit_length()
        while (1<<P)%S!=1%S:P+=1
        E=sum(1<<(P*k) for k in range(S))
        M=[e*E for e in L]
        w=[W(e) for e in M]
        assert all(e%S==0 for e in M+w)
        k=right+max(M).bit_length()+8
        aa=M[u]*a*D
        # Choose k in a fixed residue class so v2 of the constant is sufficient.
        q2=(a*D)&-(a*D)
        pow2=M[u]&-M[u]
        res=((w[u]//pow2)*pow(odd(M[u]),-1,q2)-a*t0-i)%q2
        # For multiple prescribed increments the recursion for k can be enormous.
        # For these exact replay tests choose admissible i from a prescribed short k,
        # using free higher bits of i to separate rows. The first row stays unchanged.
        if u:
            i=((w[u]//pow2)*pow(odd(M[u]),-1,q2)-a*t0-k)%q2
            i+=q2*(10000+10000*u)
            rows[u]=(a,b,i)
        else:
            k+=(res-k)%q2
        assert (M[u]*(a*t0+i+k)-w[u])%((aa&-aa))==0
        while True:
            assert k<12000
            du=[]
            for v,(av,bv,iv) in enumerate(rows):
                d=Fraction(bv*(M[u]*(i+k)-w[u]),b)-M[v]*(iv+k)+w[v]
                assert d.denominator==1
                du.append(int(d))
            if du.count(0)==1:break
            k+=q2
        assert du[u]==0
        mod=b*Q*(1<<k)
        y=w[u]-M[u]*(a*t0+i+k)
        g=gcd(aa,mod)
        assert y%g==0
        sol=(y//g)*pow(aa//g,-1,mod//g)%(mod//g)
        t0+=D*sol
        D*=mod//g
        t0%=D
        steps.append((k,M,w[u]))
        ds.append(du)
        right=k
    h=right+3
    for u,((a,b,i),(k,M,wu)) in enumerate(zip(rows,steps)):
        for v,(av,bv,iv) in enumerate(rows):
            dv=Fraction(bv*(M[u]*(i+k)-wu),b)-M[v]*(iv+k)+W(M[v])
            assert dv.denominator==1 and (dv==0)==(u==v)
            ds[u][v]=int(dv)
    t=t0+D*((1<<(h+max(abs(i).bit_length() for a,b,i in rows)+70))//D+1)
    xs=Fraction(t)*(x0+Fraction(1,16<<h))
    x=xs.numerator//xs.denominator
    R=[]
    for (a,b,i), (k,M,w),u in zip(rows,steps,range(m)):
        r,rem=divmod(M[u]*(a*t+i+k)-w,b<<k)
        assert rem==0 and r%Q==0 and r>0
        R.append(r)
    direct=0
    for v,(a,b,i) in enumerate(rows):
        s=a*t+i+h
        p=int((1<<h)*x0*b/a)
        z=(b*x<<h)-s*p+W(p)
        for mask in range(1<<m):
            r=x
            pv=p
            shift=0
            for u,(k,M,w) in enumerate(steps):
                if mask>>u&1:
                    r+=R[u]
                    y=M[v]<<(h-k)
                    assert pv&y==0
                    pv+=y
                    shift+=ds[u][v]<<(h-k)
            for j in [-3,0,5]:
                val=b*r+j
                word=0
                for n in range(s-h+1,s+1):
                    d,val=divmod(2*val,n)
                    assert d in (0,1) and val
                    word=2*word+d
                assert (word,val)==(pv,z+(j<<h)+shift)
                direct+=1
    return direct,h,t.bit_length(),direct*h


def run_design():
    rng=Random(272112)
    tests=[[(1,1,1),(1,3,-2),(1,2,0),(2,3,3)],
           [(2,5,0),(2,1,0),(3,5,0),(3,1,0)],
           [(1,3,0),(1,1,1),(1,5,0),(1,7,2)]]
    for _ in range(22):
        rows=[]
        while len(rows)<4:
            a,b,i=rng.randint(1,4),rng.randint(1,5),rng.randint(-5,6)
            if all((a,odd(b),i-(b&-b).bit_length())!=(aa,odd(bb),ii-(bb&-bb).bit_length())
                   for aa,bb,ii in rows):
                rows.append((a,b,i))
        tests.append(rows)
    results=[design(rows,rng.choice([1,2,3,4,5]),rng.randint(0,99),rng.randint(2,20))
             for rows in tests]
    print("designs, paths, maximum word length, maximum layer bits, total steps",
          len(tests),sum(x[0] for x in results),max(x[1] for x in results),
          max(x[2] for x in results),sum(x[3] for x in results),flush=True)


def translated(cases, seed):
    rng=Random(seed)
    total=0
    maxh=0
    # Rows have parameters (a,a,i). Times k satisfy i+k=2^d-2. The increments are t/2^k.
    for case in range(cases):
        rows=[(rng.choice([1,2,3,4,5]),rng.randint(-6,6)) for j in range(4)]
        if len(set(rows))!=len(rows):continue
        used=[]
        shift=17
        rows=[(a,i+a*shift) for a,i in rows]
        d=7
        for au,iu in rows:
            while True:
                k=(1<<d)-2-iu
                if (not used and k-d+1>5) or (used and k-d+1>used[-1][0]):break
                d+=1
            used.append((k,d))
            d+=1
        h=k+2
        maxh=max(maxh,h)
        Q=rng.randint(1,23)
        t=(Q*1234567890123456789)<<h
        p=1<<(h-3)
        for k,d in used:p+=((1<<(d-1))-1)<<(h-k)
        x=((2*p+1)*t>>(h+1))+rng.randint(0,Q-1)
        for av,iv in rows:
            # z_v is calculated for the common unmodified word
            end=av*t+iv+h
            z=(av*x<<h)-end*p+W(p)
            for mask in range(1<<len(rows)):
                r=x
                pv=p
                delta=0
                for u,((au,iu),(k,d)) in enumerate(zip(rows,used)):
                    if mask>>u&1:
                        r+=t>>k
                        pv+=1<<(h-k)
                        delta+=(iu-iv)<<(h-k)
                for off in [-1,0,2]:
                    val=av*r+off
                    word=0
                    for n in range(end-h+1,end+1):
                        b,val=divmod(2*val,n)
                        word=2*word+b
                        assert val>0 and b in (0,1)
                    assert (word,val)==(pv,z+(off<<h)+delta)
                    total+=1
    print("short carry runs, peak length",total,maxh,flush=True)


def finite():
    from sympy import Matrix,eye
    from sympy.matrices.normalforms import hermite_normal_form
    # Full table with the usual absorbing 0, tested at finite cutoff only.
    final=7603
    y=np.ones(final,dtype=np.int8)
    y[0]=0
    table={final:y}
    for n in range(final,1000,-1):
        y=y[(2*np.arange(n-1))%n]
        table[n-1]=y
    checks=[[(a,a,i,j) for a in (1,2,3) for i in range(2) for j in range(2)],
            [(1,1,i,j) for i in range(4) for j in range(4)],
            [(a,b,i,j) for a,b in ((1,1),(2,1),(2,3),(3,2),(3,1)) for i in range(2) for j in range(2)]]
    for check in checks:
        normalized={}
        for a,b,i,j in check:
            d=(b&-b).bit_length()-1
            normalized[a,odd(b),i-d,Fraction(j,1<<d)]=(a,b,i,j)
        rows=list(normalized.values())
        for t in range(1012,2452,12):
            r=np.arange(t//20,t*3//5,3)
            arr=np.vstack([np.ones_like(r)]+[table[a*t+i][b*r+j] for a,b,i,j in rows])
            for a,b,i,j in check:
                d=(b&-b).bit_length()-1
                aa,bb,ii,jj=normalized[a,odd(b),i-d,Fraction(j,1<<d)]
                assert np.array_equal(table[a*t+i][b*r+j],table[aa*t+ii][bb*r+jj])
            if np.linalg.matrix_rank(arr.astype(float))<len(rows)+1:continue
            h=hermite_normal_form(Matrix(arr.tolist()))
            if h==eye(len(rows)+1):
                print("finite integer span, input coordinates before and after merging, t,M,layers,min r,step,max r,dimension",len(check),len(rows),t,final,
                     len(set((a,i) for a,b,i,j in rows)),int(r[0]),3,int(r[-1]),len(rows)+1)
                break
        else:raise AssertionError(rows)


if __name__=='__main__':
    check_w()
    run_design()
    translated(12,430)
    finite()
