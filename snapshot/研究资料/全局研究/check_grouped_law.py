"""Check grouped tails, weighted cuts and changed reference words exactly."""
from collections import Counter
from itertools import product


def W(x):
    return sum((x & (1<<i))*i for i in range(x.bit_length()))


def F(s,x):
    return s*x-W(x)


def check_splits():
    count=0
    for h in range(3,13):
        for r in [0,1,2,7]:
            classes=[]
            for c in range(1,1<<h,2):
                m=(W(c)-r)*pow(c,-1,1<<h)%(1<<h)
                classes.append((m,c))
            old=0
            for ell in range(1,h):
                k=h-ell
                bins=Counter((m,c%(1<<ell)) for m,c in classes)
                assert len(bins)>=old
                old=len(bins)
                if ell<k:
                    continue
                z=Counter(bins.values())
                # Every odd low k-bit word gives an array v -> P_{s-ell,k}(v)
                ref=Counter()
                for u in range(1,1<<k,2):
                    s=(W(u)-r)*pow(u,-1,1<<k)%(1<<k)
                    ref.update(Counter(F(s-ell,x)%(1<<k) for x in range(1<<k)).values())
                assert z==Counter({a:b*(1<<(ell-k)) for a,b in ref.items()})
                count+=1
    return count


def check_physical():
    cases=0
    for h in range(2,8):
        # The terminal layer is large enough to turn all formal histories into legal ones.
        for m in range(2**h+2,2**(h+1)+2):
            direct=Counter()
            for y in range(1,m-h+1):
                w=0
                v=y
                for s in range(m-h+1,m+1):
                    bit,v=divmod(2*v,s)
                    w=w*2+bit
                    if v==0:
                        break
                if s==m and v<=1:
                    for ell in range(1,h):
                        direct[v,ell,w%(1<<ell)]+=1
            inv=Counter()
            for r in (0,1):
                for ell in range(1,h):
                    k=h-ell
                    for c in range(1,1<<ell,2):
                        a,b=divmod(F(m,c)+r,1<<ell)
                        if not b:
                            inv[r,ell,c]=sum((F(m-ell,x)+a)%(1<<k)==0 for x in range(1<<k))
            assert direct==inv
            cases+=m-h
    return cases


def check_reference():
    ctr=0
    for g,H in product(range(3),range(1,5)):
        Q=1<<(g+H)
        for T in range(3*Q,4*Q):
            # Check every legal target, including those with quotient digits 1.
            before=[[] for _ in range(H+1)]
            for y0 in range(1,T-g+1):
                z=y0
                for m in range(T-g+1,T+1):
                    z=2*z%m
                before[0].append(z)
                for j in range(1,H+1):
                    z=2*z%(T+j)
                    before[j].append(z)
            for y in range(1,T+1):
                z=y
                w=0
                for j in range(1,H+1):
                    prev=z
                    b,z=divmod(2*z,T+j)
                    w=2*w+b
                    if 1<=z<=T+j-(1<<(g+j)):
                        back=[x for x in range(1<<(g+j)) if (x-w)%2 and
                              (F(T+j,x)-F(T+j,w)+(y<<j))%(1<<(g+j))==0]
                        assert len({(x-w)%4 for x in back})<=1
                        real=sum(v==z and u!=prev for u,v in zip(before[j-1],before[j]))
                        assert real==len(back),(g,H,T,j,y,back,real)
                        ctr+=1
    return ctr


if __name__=='__main__':
    print('weighted split distributions and ordering',check_splits())
    print('physical grouped starts',check_physical())
    print('arbitrary target first-merge checks',check_reference())
