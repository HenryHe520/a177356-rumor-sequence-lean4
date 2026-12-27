"""Signed unit starts near powers of two. Exact integer computations only."""
from collections import Counter
from itertools import product
from time import monotonic

def W(x):
    w = 0
    while x:
        bit = x & -x
        w += bit * (bit.bit_length()-1)
        x -= bit
    return w

def first_block(H,a):
    N = 1<<H
    w = H+a
    assert w>=2 and N>4*H+2*abs(a)
    yield N
    for p in range(1,H+1):
        d = (1<<p)-w-2
        yield d
        if d>0:
            yield d-(N+w)

def successful(q,H,a,c,stats):
    # Use the value Y and the unique binary carries to enumerate suffixes.
    N = 1<<H
    M = 1<<c
    s = 2*H+c+a
    w = H+a
    if q==0:
        return True
    length = H+c
    top=N*M
    # Y cannot be zero or negative. A positive signed value's weighted
    # value at N+s exceeds -top, by the leading term bound.
    lo = max(1,(q-2)*top//(N+w)+1)
    hi = min(top-1,((q+2)*top-1)//(N+w))
    for y in range(lo,hi+1):
        carry = s*y-W(y)-(q*M-y)*N
        stats["tests"]+=1
        if not 0<=carry<top or (carry&1):
            continue
        if (~(y^carry)) & (carry^(carry>>1)):
            continue
        x=q
        for j in range(length-1,-1,-1):
            digit=((y>>j)&1)+((carry>>j)&1)-2*((carry>>(j+1))&1)
            assert -1<=digit<=1
            i=N+s-j
            x=2*x-i*digit
            if abs(x)>=i:
                break
        else:
            assert x==0
            return True
    return False

def direct(H,a,stats):
    S={1}
    answers=[]
    for step in range(1,3*H+1):
        i=(1<<H)+a+step
        stats["states"]+=len(S)
        S={2*x-i*d for x in S for d in (-1,0,1) if abs(2*x-i*d)<i}
        if step==H:
            assert set(first_block(H,a))==S
            assert (0 in S)==((H+a+2).bit_count()==1)
        if step>=2*H:
            answers.append(0 in S)
    return answers

def lemma(stats):
    for b in range(2,12):
        Q=1<<b
        for digits in product((-1,0,1),repeat=b):
            y=sum(v<<i for i,v in enumerate(digits))
            w=sum((v*i)<<i for i,v in enumerate(digits))
            D=min(y%Q,(-y)%Q)
            if not D:
                continue
            l=D.bit_length()
            for s in (b,b+3,2*b,3*b+1):
                stats["lemma_trials"]+=1
                if s-l<=5 or (s+8)*D>=Q or (s*y-w)%Q:
                    continue
                p=1<<((s-l)*D).bit_length()
                assert (s-l)*D<p<(s-l+8)*D
                stats["lemma_cases"]+=1

def exact():
    stats=Counter()
    lemma(stats)
    for a in (-2,0,1,3):
        for H in range(5,15):
            expected=direct(H,a,stats)
            for c,wanted in enumerate(expected):
                got=any(successful(abs(q),H,a,c,stats) for q in first_block(H,a))
                stats["compared"]+=1
                assert got==wanted, (H,a,c,got,wanted)
    print("direct",dict(stats),flush=True)
    stats=Counter()
    for a in (-2,0,1,3):
        hits=[]
        for H in range(5,193):
            if any(successful(abs(q),H,a,0,stats) for q in first_block(H,a)):
                hits.append(H)
        print("exact 2H",a,hits,flush=True)
    print("2H",dict(stats),flush=True)

def possibly(h,a,c,q):
    if q==0:
        return True
    N = 1<<h
    M = 1<<c
    w = h+a
    s = 2*h+c+a
    yl = ((q-2)*M*N)//(N+w)+1
    yh = ((q+2)*M*N-1)//(N+w)
    # Use every b<=h that might help via the signed power lemma.
    centre=(yl+yh)//2
    radius=max(centre-yl,yh-centre)
    b=h
    while b>c:
        mask=(1<<b)-1
        d=min(centre&mask,(-centre)&mask)
        lo,hi=d-radius,d+radius
        if lo<=0:
            break
        if (s+8)*hi<1<<b and s-hi.bit_length()>5:
            lower=(s-hi.bit_length())*lo
            upper=(s-lo.bit_length()+8)*hi
            if 1<<lower.bit_length() >= upper:
                return False
        b=min(b-1,d.bit_length())
    return True

def long():
    for h in (100,127,161,191,256,327,500,777,900,1000,1024,1234,1536,1777,2048):
        c=h-3*(h-1).bit_length()-20
        order=2*h+c
        counts=[]
        for a in (-2,0,1,3):
            counts.append(sum(possibly(h,a,c,abs(q)) for q in first_block(h,a)))
        print("remaining",h,order,counts,flush=True)

if __name__=="__main__":
    exact()
    long()
