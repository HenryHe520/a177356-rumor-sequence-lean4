"""Dyadic interval certificates for the strict probability inequality.
The values of the distribution function itself need not be approximated.
"""
from collections import Counter
from functools import lru_cache
from random import Random

@lru_cache(maxsize=16384)
def left(n,d,a,h):
    r=a
    word=0
    for i in range(n+1,n+h+1):
        r*=2
        word*=2
        if r>i<<d:
            r-=i<<d
            word+=1
        assert 0<r<(i+2)<<d
    return word

def value(n,u,h):
    # exact 2^h f_n(u/2^h), evaluated in blocks of eight bits
    assert 0<=u<1<<h
    ans=0
    off=0
    while u:
        z=u&255
        ans+=((n+h-off)*z-W8[z])<<off
        u>>=8
        off+=8
    return ans

W8=[sum(((a>>i)&1)*i*(1<<i) for i in range(8)) for a in range(256)]

def certify(n,d,a,b):
    # a/2^d and b/2^d are the two smaller thresholds
    M=max(16,1<<(n+d).bit_length())
    k=M.bit_length()-2
    s=M-n
    J=s+2*k+2
    L=J+k+2
    assert (1<<L)==(2*M**3)<<s
    h=L+2
    x=left(n,d,a,h)
    y=left(n,d,b,h)
    assert x+y+6<=1<<h
    if (x&y)>>(h-J):
        # x+y and its true endpoint two units farther right, plus four units
        for u in range(x+y,x+y+6):
            assert (value(n,u,h)+n+h+2)<<d < (a+b)<<h
        return "overlap"
    P=(x>>(h-s))+(y>>(h-s))
    D=P+1
    assert D<1<<s
    assert (((x^y)>>(h-s-k))&((1<<k)-1))==(1<<k)-1
    # The extra interval is one whole cell at the following resolution.
    j=s+k+3
    start=(D<<(j-s))+1
    assert (start<<(h-j))>=x+y+2
    assert (value(n,start,j)+n+j+2)<<d < (a+b)<<j
    assert j<=L
    return "complement"

def check_gap(n,v,j):
    k=j.bit_length()
    h=2*k+3
    x=left(n,0,1,h)
    y=left(n,0,v,h)
    assert ((x&y)>>(h-k))&1
    for u in range(x+y,x+y+6):
        assert value(n,u,h)+n+h+2<(v+1)<<h
    assert 32*n*n>=1<<(2*k+1)
    return True

def run():
    cnt=Counter()
    for d in range(4):
        for n in range(1,41):
            z=(n+2)<<d
            for a in range(1,z//3+1):
                for b in range(a,(z-a)//2+1):
                    cnt[certify(n,d,a,b)]+=1
    print("all sorted positive triples n=1..40 d=0..3",dict(cnt))
    rng=Random(177356)
    cnt=Counter()
    for _ in range(2000):
        n=rng.randint(1,640)
        d=rng.randint(0,28)
        z=(n+2)<<d
        u,v=sorted(rng.sample(range(1,z),2))
        a,b,c=sorted((u,v-u,z-v))
        cnt[certify(n,d,a,b)]+=1
    print("further triples",dict(cnt))
    c=0
    for n in range(32,400):
        j=n+1
        while j-n<j.bit_length():j+=1
        if j&(j-1)==0:continue
        assert j-n==j.bit_length()
        for v in range(1,n):
            w=v
            for i in range(n+1,j+1):
                digit=2*w>=i
                w=(2*w)%i
                if w==0:break
            if w and digit:
                c+=int(check_gap(n,v,j))
    print("forced overlap cases with 1/(32 n^2) certificate",c)

if __name__=="__main__":run()
