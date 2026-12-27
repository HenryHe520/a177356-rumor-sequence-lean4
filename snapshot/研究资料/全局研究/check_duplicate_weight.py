"""Single repeated weight.  Integer checks, including witnesses up to a finite cutoff."""
from check_opposite_grids import reset


def greedy(a,s):
    word=0
    for i in range(1,s+1):
        w=i<<(s-i)
        b=int(a>=w)
        a-=b*w
        word=2*word+b
    return word,a


def check_pair(a,s,r):
    assert 0<a-s<a<1<<(s+1)
    hi,b=greedy(a,s)
    lo,c=greedy(a-s,s)
    assert (hi&3,b)==(2,r+2)
    assert (lo&3,c)==(1,r)
    assert hi-lo==1


def rows(s,h):
    f=[]
    for x in range(s):
        for i in range(s+1,s+h+1):
            x=2*x%i
        f.append(int(x!=0))
    return f


def witnesses(s,h):
    f=rows(s,h)
    rise=[r for r in range(s-2) if f[r:r+3:2]==[0,1]]
    fall=[r for r in range(s-2) if f[r:r+3:2]==[1,0]]
    if s%2:
        n=(s+1)//2
        assert f[n:]==f[:n-1]
        if any(f) and (n%2 or f!=[j%2 for j in range(s)]):
            assert any(r<n for r in rise) and any(r<n for r in fall)
    elif any(f[::2]):
        assert any(r%2==0 for r in rise)
    return rise,fall


def enumerate_pairs(s):
    buckets=[[] for i in range(s-2)]
    for a in range(1<<(s+1)):
        hi,b=greedy(a,s)
        if hi%4==2 and 2<=b<s:
            check_pair(a,s,b-2)
            buckets[b-2].append(a)
    for r,values in enumerate(buckets):
        assert values and values[0]==2*s+r
        assert all(v-u>2*s+r for u,v in zip(values,values[1:]))
    return sum(map(len,buckets))


def grid(t):
    bits=reset(t)
    m=t+len(bits)
    word=int(''.join(map(str,bits)),2)
    s=m+2*m.bit_length()+5
    s+=(1-s)%4
    assert 3*s<1<<(s-m)
    hits=0
    for h in (1,5,11):
        up,down=witnesses(s,h)
        if not up:
            assert not down
            continue
        for li in (up,down):
            r=li[-1]
            off=(word<<(s-m))+2*s+r
            assert 0<off-s<off<1<<(s-t)
            f=rows(s,h)
            for j in range(1<<(t+1)):
                a=(j<<(s-t))+off
                check_pair(a,s,r)
                assert (f[r],f[r+2])==((0,1) if li is up else (1,0))
                hits+=1
    print('grid t',t,'prefix end',m,'duplicate at',s,'pairs',hits,flush=True)
    return hits


if __name__=='__main__':
    n=sum(enumerate_pairs(s) for s in range(8,17))
    print('through s=16, exact paired representations',n,flush=True)
    for s in range(8,513):
        for h in (1,2,4,8,19,57):
            witnesses(s,h)
    print('finite horizon rows',505*6,flush=True)
    total=sum(grid(t) for t in (4,8,10,12))
    assert total
    print('all translated grid tests',total)
    print('OK')
