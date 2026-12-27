"""Integer checks of the carry lemma, the interval lift and the edge cancellations.
The bounds at asymptotic scales still require the proofs in the accompanying notes.
"""
from collections import Counter
from itertools import product
from random import Random
from math import prod

rng=Random(621853)
checks=Counter()


def weight(x,t):
    return sum((t-j)*(x & (1 << j)) for j in range(t))


def cube(s):
    return [(i,(-1)**i.bit_count()) for i in range(1<<s)]


def vertices(x,h):
    return [x+sum(a for j,a in enumerate(h) if i>>j&1) for i,_ in cube(len(h))]


def pairs():
    for s in range(2,11):
        l=s.bit_length()
        for k in range(l+1,l+4):
            for offset in (0,2,11):
                for above in (1,5):
                    j=l+k+offset
                    t=j+above
                    cin=[rng.randrange(s+1) for i,_ in cube(s)]
                    a,b=(1<<k)-s,(3<<(k-1))-s
                    sums=[]
                    for x in [a,b]:
                        ans=0
                        for (i,sign),c in zip(cube(s),cin):
                            y=((x+i.bit_count())<<l)+c
                            assert y>>(l+k+1)==0
                            assert y>>l==x+i.bit_count()
                            ans+=sign*weight(y<<offset,t)
                            checks['carry_vertices']+=1
                        sums.append(ans)
                    assert sums[1]-sums[0]==(-1)**s*(1<<j)
                    checks['strict_pairs']+=1


def transfer(s,t):
    P=1<<t
    masks=cube(s)
    direct=Counter()
    w=[weight(x,t) for x in range(P)]
    for x,*h in product(range(P),repeat=s+1):
        d=sum(e*w[y%P] for (_,e),y in zip(masks,vertices(x,h)))
        direct[d]+=1
        checks['direct_cubes']+=1
    state=Counter({((0,)*(1<<s),0):1})
    for j in range(t):
        fresh=Counter()
        for bits in product((0,1),repeat=s+1):
            heights=vertices(bits[0],bits[1:])
            for (c,a),n in state.items():
                v=[u+y for u,y in zip(c,heights)]
                d=sum(e*(z&1) for (_,e),z in zip(masks,v))
                fresh[tuple(z//2 for z in v),a+(d*(t-j)<<j)]+=n
        state=fresh
    tally=Counter()
    for (c,a),n in state.items(): tally[a]+=n
    assert tally==direct
    checks['transfer_histograms']+=1


def lift(s,t,lo,size):
    P=1<<t
    M=(2*s+12)*P
    ind=range(lo,lo+size)
    rep={x%M:x for x in ind}
    cnt=Counter(i-j for i in range(P) for j in range(P))
    assert sum(cnt.values())==P*P
    assert all(v==P-abs(i) for i,v in cnt.items())
    for h in product(cnt,repeat=s):
        for x in ind:
            actual=vertices(x,h)
            lifted=[rep.get(a%M) for a in actual]
            assert all(a in ind for a in actual)==(None not in lifted)
            if None not in lifted:
                assert lifted==actual
                assert all(a%P==(a%M)%P for a in actual)
                checks['supported_lifts']+=1
            checks['integer_lifts']+=1


def shifts():
    # gamma and the offset have a common integer denominator. Keep three
    # digits, remove three bands, and check every cube with no boundary error.
    t=3
    P=1<<t
    bands=[(3,3),(6,2),(8,2)]
    for direction in [-1,1]:
        den=65537
        step=direction*13
        L=4900
        for _ in range(2500):
            X0=rng.randrange(-3*den,4*den)
            u=rng.randrange(-4*L,4*L)
            z=[[rng.randrange(P),rng.randrange(P)] for _ in bands]
            h=[[round(a*den/(P*step)) for a in row] for row in z]
            signed=0
            remaining=0
            quadratic=0
            grid=True
            X=X0+u*step
            p=P*X//den
            for i,sign in cube(3):
                U=u+sum(row[i>>a&1] for a,row in enumerate(h))
                Z=sum(row[i>>a&1] for a,row in enumerate(z))
                Y=X0+U*step
                code=(Y<<10)//den
                signed+=sign*weight(code%1024,10)
                remaining+=sign*(weight((p+Z)%P,t)<<7)
                quadratic+=sign*(7*U*U-5*U+13)
                diff=abs(P*(Y-X)-Z*den)
                assert diff<=3*P*abs(step)//2
                if diff<min(P*X%den,den-P*X%den):
                    assert P*Y//den==p+Z
                else: grid=False
                inside=(0<=U<L)
                estimate=0<=direction*((p+Z)*den-X0*P)<abs(step)*P*L
                if inside!=estimate:
                    assert min(abs(Y-X0),abs(Y-X0-L*step))*P<=den+diff
                    checks['interval_boundary']+=1
                for a,(j,e) in enumerate(bands):
                    if i>>a&1: continue
                    other=Y+step*(h[a][1]-h[a][0])
                    delta=(other-Y)*(1<<j)-(z[a][1]-z[a][0])*den*((1<<j)//P)
                    g=1<<(j+e)
                    if (abs(delta)<<e)<min((Y*g)%den,den-(Y*g)%den):
                        assert Y*g//den%(1<<e)==other*g//den%(1<<e)
                        checks['protected_edges']+=1
                    else:
                        grid=False
                        checks['near_grid']+=1
            assert quadratic==0
            if grid:
                assert signed==remaining
                checks['matched_cubes']+=1
    assert checks['matched_cubes'] and checks['near_grid'] and checks['interval_boundary']


if __name__=='__main__':
    pairs()
    for s,limit in [(2,5),(3,4),(4,2)]:
        for t in range(1,limit+1): transfer(s,t)
    for s,t in [(2,3),(3,2),(4,2)]:
        for lo in [-167,-3,4,291]:
            for size in [3,2*(1<<t)+1]: lift(s,t,lo,size)
    shifts()
    for k,n in sorted(checks.items()): print(k,n)
    print('OK')
