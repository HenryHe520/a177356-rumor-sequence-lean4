"""Exact odd/even origin test. Word sums are bit positions mod 2^(h+1)."""
def mask(t,h):
    s=1
    for i in range(1,h+1):
        width=1<<(i+1)
        # Spread bits j -> 2j using bytes conversion for the small verification runs.
        a=sum(1<<(2*j) for j in range(width//2) if s>>j&1)
        v=(t+i)%width
        s=a|(((a<<v)|(a>>(width-v)))&((1<<width)-1))
    return s

def direct_mask(t,h):
    m=1<<(h+1)
    p=(1<<m)-1
    s=1
    for i in range(1,h+1):
        v=((t+i)<<(h-i))%m
        s|=((s<<v)|(s>>(m-v)))&p
    return s

def full(s,h):
    half=1<<h
    return s>>half==s&((1<<half)-1)

def labels(t,h,s):
    width=1<<(h+1)
    return [((s>>(-v%width))&1)+2*((s>>((width//2-v)%width))&1)
            for v in range(1,t+h+2)]

def interior(t,h):
    v=[1 if x%2==0 else 2 for x in range(t+2)]
    for n in range(t+1,t+h+1):
        w=[0]*(n+2)
        for x in range(1,n+1):
            for y in [2*x,2*x-n]:
                if 1<=y<=n+1:w[y]|=v[x]
        v=w
    return v[1:]

def fold(t,h,parity):
    a={min(x,t+2-x) for x in range(1,t+2) if x%2==parity}
    for n in range(t+1,t+h+1):
        a={min(2*x,n+2-2*x) for x in a}
    return a

def test():
    jobs=sites=small=lost=0
    for t in range(2,178,2):
        for h in range(11):
            s=direct_mask(t,h)
            if h<=7:assert s==mask(t,h)
            a=labels(t,h,s)
            assert a==interior(t,h)
            assert all(y!=2 for y in a)==(fold(t,h,1)<=fold(t,h,0))
            assert not full(s,h) or 2 not in a
            if t+h+1>=2**(h+1):
                assert full(s,h)==(2 not in a)
                small+=1
            if not full(s,h) and 2 not in a:lost+=1
            jobs+=1;sites+=len(a)
    print('mask vs paths',jobs,'terminal sites',sites,'full strips',small,'extra eliminations on short strips',lost)

def sieve(last):
    prev={0}
    print('h first_pivot first_other left even_total other_classes_if_few')
    for h in range(1,last+1):
        nex=set()
        other=[]
        piv=0
        for p in prev:
            for t in (p,p+2**h):
                n=t+h
                if n%2**(h+1)==2**h:
                    piv+=1
                elif h>=4 and n%8:
                    nex.add(t)
                elif full(direct_mask(t,h),h):
                    other.append(t)
                else:
                    nex.add(t)
        assert len(nex)+piv+len(other)==2*len(prev)
        print(h,piv,len(other),len(nex),2**h,sorted(other) if len(other)<=16 else sorted(other)[:8],flush=True)
        prev=nex

def verify_sieve(last):
    checks=0
    for h in range(4,last+1):
        for t in range(0,2**(h+1),2):
            if (t+h)%8:
                assert full(direct_mask(t,h),h)==full(direct_mask(t,h-1),h-1),(t,h)
                checks+=1
    print('independent no-new-pair sites',checks)

if __name__=='__main__':
    import sys
    test()
    verify_sieve(12)
    sieve(int(sys.argv[1]) if len(sys.argv)>1 else 16)
