"""First times of complete pairing of formal words. Uses only Python integers."""
from functools import lru_cache
from pathlib import Path
import sys

def valuation(j):
    assert j>0
    return (j & -j).bit_length()-1

def shift(x,t,M):
    t%=M
    return ((x<<t)&((1<<M)-1)) | (x>>(M-t))

def counts(weights,d):
    M=1<<d
    A=1
    B=0
    for k in weights:
        u=k%M
        if not u:
            continue
        A1=shift(A,u,M)
        B |= shift(B,u,M) | (A&A1)
        A |= A1
    return A,A&~B

def singleton(A,B,t,d):
    return B & ~shift(A,t,1<<d)

def periodic(A,d):
    return A==shift(A,1<<(d-1),1<<d)

def whole(h,s):
    return counts([(s-i)<<i for i in range(h)],h+1)[0]

def full(h,s):
    return periodic(whole(h,s),h+1)

def initial():
    # Test terminal parameter with an odd part at some level below 11.
    for s in range(2,2048,2):
        upper=3 if s%8 else 11
        assert any(counts([(s-i)<<i for i in range(b)],b)[1]
                   for b in range(valuation(s)+1,upper+1))
    assert counts([i<<i for i in range(1,11)],11)[1]

def band(a,d):
    # Shift by a positions. Terms with valuation outside [a,a+d) omitted.
    w=[]
    for i in range(max(1,a-(a+d).bit_length()),a+d):
        j=i+valuation(i)
        if a<=j<a+d:
            c=(i<<(i-a)) if i>=a else (i>>(a-i))
            w.append(c%(1<<d))
    return tuple(w)

@lru_cache(None)
def extra(weights):
    A,B=counts(weights,8)
    assert B
    return tuple(u for u in range(1,256) if not singleton(A,B,u,8))

@lru_cache(None)
def delayed(weights,R):
    A,B=counts(weights,16)
    assert B
    for v in R:
        for k in range(256):
            u=v+256*k
            if not singleton(A,B,u,16):
                return u
    return 0

def verify(K):
    R={3:(),11:()}
    for a in range(11,K,8):
        R[a+8]=bad=extra(band(a,8))
        if bad:
            assert a>=35
            u=delayed(band(a,16),bad)
            if u:
                print('larger block needed',a,u,flush=True)
                raise ValueError
    return R

def completions(a,h,lifts):
    # s multiple of 2^a. Lower active digits have a singleton.
    d=h+1-a
    M=1<<d
    # All other active weights are independent of s through this precision.
    assert a-(a+d).bit_length()>=d or (a==11 and d<=8)
    A,B=counts(band(a,d),d)
    U=A&~shift(A,M//2,M)
    if not U:
        return  # already paired without the last bit
    # A and U are centrally symmetric, so testing one direction suffices.
    V=(1<<M)-1
    while U and V:
        b=U&-U
        U^=b
        V &= shift(A,M//2-(b.bit_length()-1),M)
    while V:
        b=V&-V
        V^=b
        v=b.bit_length()-1
        if lifts==(0,) or v%256 in lifts:
            assert periodic(A|shift(A,v,M),d)
            yield v<<a

def classify(R,K):
    history={}
    for h in range(2,K+1,2):
        a=0 if h==2 else h-(h-3)%8
        if h<12:
            cand=[s for s in range(0,2<<h,2 if h==2 else 8) if full(h,s)]
        else:
            cand=list(completions(a,h,(0,)))
            if R[a]:
                cand.extend(completions(a-8,h,R[a]))
        # Exclude previous times; store T, not s.
        old=[(j,S) for j,S in history.items() if j<=h.bit_length()+16]
        tlist=set()
        for s in cand:
            t=(s-h)%(2<<h)
            if all((t%(2<<j)) not in S for j,S in old):
                tlist.add(t)
        if tlist: history[h]=tlist
    return history

def crosscheck(Y):
    # Independent full subset recursion up to 16, no cut by active valuation.
    trials=0
    ys=[0]
    for h in range(2,17,2):
        new=[]
        paired=set()
        for a in ys:
            for c in range(4):
                t=a+(c<<(h-1))
                m=2<<h
                z=1
                for j in range(1,h+1):
                    b=((t+j)<<(h-j))%m
                    z|=shift(z,b,m)
                if z>> (m//2)==z&((1<<(m//2))-1):
                    paired.add(t)
                else:new.append(t)
                trials+=1
        assert paired==Y.get(h,set())
        ys=new
    print('direct checks',trials,'remaining',len(ys),flush=True)

def short_code(h,t):
    s=(t+h)%(2<<h)
    k=max(0,h-15)
    assert s%(1<<k)==0
    return s>>k

def report(Y,H,path):
    print('first',[(j,len(S)) for j,S in Y.items()][:30],flush=True)
    print('lengths',len(Y),'patterns',sum(map(len,Y.values())),flush=True)
    print('max deficit',max((h-valuation(s),h) for h,V in Y.items()
                             for t in V if (s:=(t+h)%(2<<h))),flush=True)
    with path.open('w',encoding='ascii') as f:
        f.write('h\t(t+h) mod 2^(h+1) divided by 2^max(0,h-15)\n')
        for h,S in Y.items():
            f.write(str(h)+'\t'+' '.join(str(u) for u in
                    sorted(short_code(h,t) for t in S))+'\n')
    for j in (16,32,64,128,256,512,1024,H):
        if j>H:continue
        remain=(1<<j)-sum(len(S)<<(j-k) for k,S in Y.items() if k<=j)
        print('h',j,'allowed even fraction times 10^18 floored',remain*10**18>>j)

if __name__=='__main__':
    H=int(sys.argv[1]) if len(sys.argv)>1 else 8192
    J=int(sys.argv[2]) if len(sys.argv)>2 else 1<<20
    assert 16<=H<=J and not H%2
    initial()
    R=verify(J)
    print('tested through',J,'different 8-bit lists',extra.cache_info().misses,
          'different 16-bit checks',delayed.cache_info().misses,flush=True)
    print('delayed',sum(bool(u) for u in R.values()),
          'max delayed classes in band',max(map(len,R.values())),flush=True)
    Y=classify(R,H)
    crosscheck(Y)
    report(Y,H,Path(__file__).parent/('pairing_'+str(H)+'.tsv'))
