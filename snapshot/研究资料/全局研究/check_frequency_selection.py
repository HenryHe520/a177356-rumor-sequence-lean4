"""Independent arithmetic checks, then size-biased sampling with full inverse trees."""
from collections import defaultdict
from fractions import Fraction
from random import Random
from math import atan,cos,pi,prod,sqrt
from cmath import exp
from statistics import mean,stdev
from check_history_tree import iterator
from check_colored_words import F

def e(n,q):
    return exp((2j*pi)*((n%q)/q))

def exact():
    rng=Random(607)
    phases=measures=ties=0
    for h in range(1,8):
        Q=1<<h
        words=[]
        for _ in range(12):
            z=[rng.choice([1,-1,1j,-1j]) for i in range(h)]
            p=Fraction(1)
            ans=0
            for a in reversed(z):
                ans+=p/2
                p*=Fraction(1+int(a.real),2)
            words.append(([prod(z[i] for i in range(h) if (x>>i)&1) for x in range(Q)],ans+p))
        for b in range(1,Q+1):
            g=(b&-b).bit_length()-1
            words.append(([e(b*x,Q) for x in range(Q)],Fraction(1+g,2) if b<Q else 1+Fraction(h,2)))
        q2=[0.]*len(words)
        for s in range(Q):
            a=defaultdict(list)
            t=s+3*Q-h
            for x in range(Q):
                a[F(s,x)%Q].append(x)
            for j,(w,ans) in enumerate(words):
                q2[j]+=sum(abs(sum(w[x] for x in group))**2 for group in a.values())
            for xs in a.values():
                v=F(s,xs[0])%Q
                for g in range(1,h):
                    m=h-g
                    b=(-(t+1))%(1<<g) or (1<<g)
                    for x in xs:
                        u=x%(1<<m);y=x>>m
                        jx=F(g,y)-y
                        assert ((v+b*x)-(F(s,u)+b*u+(jx<<m)))%Q==0
                        bc=(-(t+3))%(1<<g) or 1<<g
                        assert ((v+bc*x)-(F(s,u)+bc*u+((F(g,y)-3*y)<<m)))%Q==0
                        ties+=2
            phases+=1
        for y,(_,c) in zip(q2,words):
            assert abs(y/Q**2-float(c))<2e-10
            measures+=1
    print('Complete phases, second-moment tests (roundoff <2e-10), adaptive congruences',phases,measures,ties,flush=True)

def I(d):
    r=sqrt(d/(2-d))
    return r*r+(1-r*r)*r*atan(1/r)

def sample(h,n,seed):
    rng=Random(seed)
    Q=1<<h
    vals=defaultdict(list)
    g=h//2
    L=1<<g
    with iterator(h) as words:
        for _ in range(n):
            s=rng.getrandbits(h)
            xs=words(s,rng.getrandbits(h))
            t=s-h
            def bias(b):
                return abs(sum(e(b*x,Q) for x in xs))/len(xs)
            for key,b in [('one',1),('odd',L-1),('quarter',1<<(h//4)),('half',L),
                          ('threequarters',1<<(3*h//4)),('half_bigodd',L*(L//2+7))]:
                vals[key].append(bias(b))
            if t%2==0:
                b=(-(t+1))%L
                vals['adaptive_even_t'].append(bias(b))
                vals['adaptive_even_t_c3'].append(bias((-(t+3))%L))
    print('H',h,'n',n,'  name     sample   std.err',flush=True)
    for k,v in vals.items(): print('%24s %.6f %.6f'%(k,mean(v),stdev(v)/sqrt(len(v))),flush=True)

if __name__=='__main__':
    exact()
    print('limits at 1/4,1/2,3/4',*[round(I(d),8) for d in (.25,.5,.75)])
    for c in (1,3):
        k=prod(abs(cos(pi*(i-c)/(1<<i))) for i in range(1,81))
        print('offset',c,'kappa finite product to 80 terms',k,'half limit',k*I(.5))
    for h,n in [(64,12000),(256,8000),(512,4000)]: sample(h,n,89+h)
