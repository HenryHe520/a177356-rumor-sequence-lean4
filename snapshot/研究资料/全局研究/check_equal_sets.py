"""Count surviving binary input cells and greedy residual intervals separately."""
from collections import Counter
from math import log2

def count(k,last=1024):
    z=[1,1]
    intervals={(0,2):1}
    W=[1]
    for i in range(1,last+1):
        t=[0]*(i+2)
        for j,p in enumerate(z):
            for a in (2*j,2*j+1):
                if a<i: t[a]+=p
                elif a>=i+k: t[a-i]+=p
        z=t
        I=Counter()
        for (l,u),p in intervals.items():
            e=min(i,2*u)
            if 2*l<e: I[2*l,e]+=p
            f=max(k,2*l-i)
            if f<2*u-i: I[f,2*u-i]+=p
        diff=[0]*(i+3)
        for (l,u),p in I.items():
            assert 0<=l<u<=i+2
            diff[l]+=p
            diff[u]-=p
        cur=0
        for j,x in enumerate(t):
            cur+=diff[j]
            assert x==cur
        intervals=I
        B=sum(t)
        W.append(sum(I.values()))
        deficit=(i+2)*W[-1]-B
        assert 0<=deficit<=(k+2)*sum(W[j-1]*min(i+2,1<<(i-j)) for j in range(1,i+1))
        if i>=32 and i&(i-1)==0:
            print("%d %4d %.9f %.9f %.6f %d"%(k,i,(B/(1<<i))*i**(k/2),
               (W[-1]/(1<<i))*i**(1+k/2),deficit/W[-1],len(I)))

def candidates(n,k):
    d=int(log2(n))-int(log2(2*(k+3)))-2
    seen=Counter()
    # Deduce the candidates from (9) and check the actual steps.
    for j in range(1,d+1):
        for U in range(1,1<<j,2):
            F=sum((n+i)*(1<<(j-i)) for i in range(1,j+1) if (U>>(j-i))&1)
            for a in range(k):
                z,E=divmod(F+a,1<<j)
                if z>n+1: continue
                v=z
                u=0
                for i in range(1,j+1):
                    w=2*v+((E>>(j-i))&1)-(n+i)
                    v=w+(n+i)*(w<0)
                    u=2*u+(w>=0)
                if u==U and w==a:
                    seen[z,j,U]+=1
    assert len({z for z,j,U in seen})==len(seen)
    assert all(c<=min(k,1<<j) for (z,j,U),c in seen.items())
    print("early",k,n,d,len(seen),sum(c==1<<j for (z,j,U),c in seen.items()))

def equality(d):
    # Greedy and rightmost maximizer diverge on exactly the first w=0.
    tot=[0]*(d+1)
    for a in range(2<<d):
        t=r=a
        killed=d+1
        diff=d+1
        for i in range(1,d+1):
            t*=2
            r*=2
            if t>>d==i: killed=min(i,killed)
            b=(t>>d)>=i
            c=(r>>d)>=i+1
            if b!=c: diff=min(i,diff)
            t-=(i*b)<<d
            r-=(i*c)<<d
        assert diff==killed
        tot[killed-1]+=1
    print("first mismatch, then none",tot)

if __name__=="__main__":
    equality(15)
    print("k n input_scaled greedy_scaled mean_deficit residual_interval_types")
    for k in range(4):
        count(k)
    for n in (1024,2026,4096,100001):
        for k in (1,2,3):
            candidates(n,k)
