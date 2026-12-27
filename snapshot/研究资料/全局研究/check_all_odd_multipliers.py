from math import gcd
from collections import Counter
from argparse import ArgumentParser
def advance(s,i):
    b=int.from_bytes(b''.join(map(sp.__getitem__,s.to_bytes((s.bit_length()+7)//8,'little'))),'little')
    return ((b | (b<<i) | (b<<(2*i))) >> (2*i-1))&((1<<(2*i+3))-1)
sp=[sum(((j>>k)&1)<<(2*k) for k in range(8)).to_bytes(2,'little') for j in range(256)]

def tails(a,l,s):
    def walk(j,w,u,v):
        if j==a-3:
            if (s>>(a-2+w))&1: yield u,v
            return
        bit=1<<(a+l-j)
        if not w&1:
            yield from walk(j-1,w//2,u,v)
        if not (w-j)&1:
            yield from walk(j-1,(w-j)//2,u+bit,v)
            yield from walk(j-1,(w+j)//2,u,v+bit)
    d=a+l
    if not l:
        yield from walk(d,0,0,0)
    elif not d&1:
        yield from walk(d-1,-d//2,1,0)

def expand(l,pairs):
    for u,v in pairs:
        if not l and u<=v:continue
        yield u,v
        fre=(8<<l)-1-u-v
        k=fre
        while k:
            yield u+k,v+k
            k=(k-1)&fre

def check(l,q,ps,st=(0,0,0,0)):
    e1,e2,g1,g2=st
    for u,v in ps:
        if special and l==8 and not (bits[(-q*u-1)%512]&bits[(-q*v-1)%512]):continue
        h=(q*u>>(l+1))+1
        k=(q*v>>(l+1))+1
        d,e=h-k,h//2-k//2
        e1|=d%2
        e2|=e%2
        g1=gcd(g1,(d<<(l+1))-q*(u-v))
        g2=gcd(g2,(e<<(l+2))-q*(u-v))
        if e1*e2*g1*g2 and g1&(g1-1)==0 and g2&(g2-1)==0:return None
    return e1,e2,g1,g2

def run(a,s,L):
    states=dict.fromkeys(range(1,4,2),(0,0,0,0))
    for l in range(L+1):
        pairs=list(tails(a,l,s))
        if not pairs:
            states|={q+(4<<l):st for q,st in states.items()}
            continue
        states={r:t for q,st in states.items() for r in (q,q+(4<<l)) if (t:=check(l,r,expand(l,pairs),st))}
        if not states:return l,None
    return L+1,(len(states),list(states.items())[:3])

def fills(P,l):
    b=1
    for i in range(1,P+1): b|=b<<(i<<(P-i))
    lo=(P+3)//2+1
    hi=3*(1<<(P-l))//4
    c=(1<<(hi-lo+1))-1
    return [(b>>((v<<(P-l))-hi))&c for v in range(1,(2<<l)+1)]

def lifts(h,P):
    s={0}
    for i in range(P,h,-1):
        s={(v+k*i)//2 for v in s for k in (-1,0,1)
           if (v+k*i)%2==0 and abs(v+k*i)<2*(i-1)}
    return len(s)==2*h-1

def formal(a):
    for l,p in enumerate([2,6,8,6,10,10]):
        d=a+l
        if d%2 or p>a-2:continue
        s=1<<(p+1)
        for i in range(p+1,d):s=advance(s,i)
        if not ((s>>(d+d//2))&1):continue
        sums={0}
        for i in range(1,p+1):sums={2*w+i*k for w in sums for k in (-1,0,1)}
        assert all(b<<(p-l) in sums for b in range(1,2<<l,2))
        assert d+2+3<=29
        return d,p
    raise ValueError(a)

def verify(A):
    global special,bits
    print('formal (a,d,P)',[(a,*formal(a)) for a in range(11,25)])
    for P,L in [(14,6),(16,7)]:
        for l in range(L+1):
            b=fills(P,l)
            assert all(x&y for x in b for y in b)
    bits=fills(16,8)
    for h,P,L in [(20,30,12),(32,46,22)]:
        assert lifts(h,P) and 8*(h+2)<1<<(h-L)
        print('prefix length, early, through l',P,h,L)
    for P,j in [(14,26),(16,26),(30,44),(46,58)]:
        s=1<<(P+2)
        for i in range(P+2,j+1):s=advance(s,i)
        assert s.bit_count()==j+1
        print('full',P,j)
    s=1<<16
    counts=Counter()
    for i in range(16,A-2):
        s=advance(s,i)
        a=i+3
        if a<25:continue
        special=(a==32)
        if a>=61:L=22
        elif a>=47:L=12
        elif a>=29:L=8 if special else 7
        else:L=6
        l,fail=run(a,s,L)
        assert fail is None,(a,L,fail)
        if not counts[l]: print('first',l,a,flush=True)
        counts[l]+=1
        if a in (28,46,60) or a%8192==0 or a==A:
            print('up to',a,sorted(counts.items()),flush=True)
    assert sum(counts.values())==A-24
    print('verified',A-24,'largest extra',max(counts))
if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--stop',type=int,default=65536)
    assert __debug__
    verify(parser.parse_args().stop)
