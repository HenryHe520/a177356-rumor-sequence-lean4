"""Check finite lifts at both exit types and exact reflected-window signs."""
from fractions import Fraction as F
from random import Random
from check_free_positions import W
from check_gap_bijection import down

def twoadic(h):
    marks,_,_=down(h)
    observed={}
    nontrivial=0
    for x in range(1<<h):
        y=W(x)%(1<<h)
        if not y:
            rv=[W(x%(1<<s))>>s for s in range(3,h+1)]
            assert all(0<=r<=i+1 for i,r in enumerate(rv))
            if x not in (0,1,(1<<h)-3,(1<<h)-4):
                first=next(i+3 for i,r in enumerate(rv) if 0<r<i+1)
                hit=first-1
                assert hit>=4 and hit%2==0
                observed[hit]=observed.get(hit,0)+1
                nontrivial+=1
        elif y==x&-x and y>=8:
            k=y.bit_length()-1
            assert k%2==1
            if k+1<h:assert k%4==1
            observed[k]=observed.get(k,0)+1
    for i in range(3,h):assert observed.get(i,0)==(1 if i%2 else 4)*marks[i]
    return nontrivial,sum(observed.values())-nontrivial

def reflected(rng,k):
    e=rng.randrange(k+1)
    t=rng.randrange(1,10)
    p=rng.randrange(1,10)
    u=rng.randrange(1<<t)
    v=rng.randrange(1<<p)
    den=1-(1<<p)
    beta=W(u)+(1<<t)*(F(t*v+W(v),den)+F(p*v*(1<<p),den*den))
    def values(s):
        a=(u+sum(v<<j for j in range(t,s,p)))%(1<<s)
        x=F(a,1<<s)
        b=F(W(a),1<<s)
        z=b-beta/(1<<s)
        assert beta.denominator%z.denominator==0
        return x,s*x-b,z%1
    s=(1<<k)-e
    x,rx,d0=values(s)
    y,ry,d1=values(s-k)
    z,rz,d2=values(s-2*k)
    assert (1-y+d0+e*x+rx+beta/(1<<s))%1==0
    assert (z-d1+(e+k)*(1-y)+2-ry-beta/(1<<(s-k)))%1==0
    assert d1==((1<<k)*d0)%1 and d2==((1<<k)*d1)%1

if __name__=="__main__":
    rng=Random(237)
    m=n=0
    for h in range(5,18):
        a,b=twoadic(h);m+=a;n+=b
    print("h=5..17 edge,center",m,n)
    for k in range(5,11):
        for _ in range(64):reflected(rng,k)
    print("384 eventual-period samples; all checks passed")
