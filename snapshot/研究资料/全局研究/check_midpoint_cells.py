"""Rigorous dyadic enclosures and exact finite branch counting."""
from collections import Counter
from fractions import Fraction
from random import Random

def midpoint(n,double_s,h=24):
    z=double_s
    a=0
    for i in range(n+1,n+h+1):
        if z==i+1:
            v=(2*a+1)<<(n+h-i)
            return v,v
        d=int(z>i+1)
        z=2*(z-i*d)
        assert 0<=z<=2*(i+2)
        a=2*a+d
    return a,a+1

def cert():
    for n in range(1,22):
        p=[midpoint(n,2*i) for i in range(n+3)]
        lo=[y[0]-x[1] for x,y in zip(p,p[1:])]
        hi=[y[1]-x[0] for x,y in zip(p,p[1:])]
        centers={(n+1)//2,(n+2)//2}
        margin=min(lo[i] for i in centers)-max(hi[i] for i in range(n+2) if i not in centers)
        assert margin>0
        print('n',n,'maximizers',sorted(centers),'certified margin times 2^24',margin)

def W(b):
    return sum(i<<i for i in range(b.bit_length()) if b>>i&1)

def overlaps(n,H):
    rows=[]
    for j in range(1,H+1):
        for B in range(1,1<<j,2):
            f=(n+j)*B-W(B)
            rows.append((f<<(H-j),(f+2)<<(H-j),j,B))
    return rows

def layers():
    freq=Counter()
    count=0
    for n in range(64,3600):
        H=n.bit_length()-1-4
        R=1<<H
        intervals=sorted(overlaps(n,H))
        assert all(b[0]-a[1]>R for a,b in zip(intervals,intervals[1:]))
        observed=Counter()
        for l,r,j,B in intervals:
            assert 0<l<r<(n+2)*R
            assert r-l==2<<(H-j)
            if l//R == (r-1)//R:
                observed[j,1]+=1
            else:
                assert l//R+1 == (r-1)//R
                assert (l+r)%(2*R)==0
                observed[j,2]+=1
            count+=1
        for j in range(1,H+1):
            assert observed[j,1]+observed[j,2]==1<<(j-1)
            if (n+j)%2==0: assert observed[j,2]==0
        freq.update(observed)
    print('short disjoint overlap intervals',count,'split intervals',sum(v for (j,r),v in freq.items() if r==2))

def finite():
    random=Random(177356143)
    total=0
    for n in range(1,40):
        for h in range(1,10):
            R=1<<h
            M=(n+2)*R
            p=Counter()
            p[0]+=1;p[M]-=1
            for l,r,j,B in overlaps(n,h):
                p[l]+=1;p[r]-=1
            q=Counter()
            for B in range(R):
                f=(n+h)*B-W(B)
                q[f]+=1;q[f+n+h+2]-=1
            assert p==q
            for _ in range(2):
                a,b=sorted(random.sample(range(M+1),2))
                v=sum((b-x if b>x else 0)*y-(a-x if a>x else 0)*y for x,y in p.items())
                assert 0<=v<=(n+h+2)*R
                total+=1
    print('exact interval indicator identities',total//2,'clipped lengths',total)

def histogram():
    for n in [128,255,1024,4096,16384]:
        H=n.bit_length()-1-4
        R=1<<H
        prob=[midpoint(n,2*i,90)[0] for i in range(n+3)]
        correction=Counter()
        for l,r,_,_ in overlaps(n,H):
            for i in range(l//R,(r-1)//R+1):
                correction[i]+=min(r,(i+1)*R)-max(l,i*R)
        hnorm=n+H+2
        num=max(abs(hnorm*(b-a)*R-((R+correction[i])<<90))
                for i,(a,b) in enumerate(zip(prob,prob[1:])))
        assert num <= (8<<90)+2*R*hnorm
        print('n',n,'h',H,'scaled max residual with rounding',float(Fraction(num,1<<90)))

if __name__=='__main__':
    cert()
    layers()
    finite()
    histogram()
