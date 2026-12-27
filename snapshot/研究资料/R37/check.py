"""Integer-only checks independent of the grouped scanner."""
from pathlib import Path
from collections import defaultdict
here=Path(__file__).resolve().parent
def word(m,x,h):
    c=0
    for i in range(1,h+1):
        b,x=divmod(2*x,m+i);c=2*c+b
        if not x:return i,c
    return None
def moment(c):
    return sum(i<<i for i in range(c.bit_length()) if c>>i&1)
def templates():
    lib=defaultdict(list)
    steps=0
    for line in (here/'templates.tsv').read_text(encoding='ascii').splitlines()[1:]:
        w,t,m,x,code=line.split()
        t,m,x=int(t),int(m),int(x)
        c=int(w,2)
        assert t>=5 and t%2==1 and m>=t+8 and len(w)==8 and c%2
        r=1; v=0
        for a in range(t+1,m+1):
            if a==m-7:assert r==x
            b,r=divmod(2*r,a)
            v=(2*v+b)%(1<<32)
            assert (r==0)==(a==m)
        assert v==int(code,16) and v%256==c and 256*x==m*c-moment(c)
        lib[c].append((t,m,x,v//256))
        steps+=m-t
    assert set(lib)==set(range(1,256,2))
    assert all(len(v)==2 and v[0][3]!=v[1][3] for v in lib.values())
    assert max(m for d in lib.values() for t,m,x,v in d)==501696
    print('library: 128 odd suffixes, two distinct prefixes each, max M=501696, steps',steps)
    return lib
def lookup(B,y,low,lib):
    M=B+8
    assert B>501696 and 0<y<B and 0<=low<2**24
    c=(256*y+M-1)//M
    if c not in lib or M*c-256*y!=moment(c):return None
    t,m,x,v=next(a for a in lib[c] if a[3]!=low)
    q,rem=divmod(M-m,256)
    assert q>0 and not rem and y==x+q*c
    return t,m,x,c,q
def test_lib(lib):
    for t,m,c in [(5,8,1),(7,14,11),(9,32,617805),(33,70,3466707479)]:
        assert word(t,1,m-t)==(m-t,c)
    for u,B,y,c in [(139161,3254278,2580542,203),(489625,3437080,1893080,141),
                    (645037,5061752,2471560,125),(735977,1449322150,968101906,171)]:
        for t,m,x,v in lib[c]:
            q,rem=divmod(B+8-m,256)
            assert t<u and q>0 and not rem and x+q*c==y
    print('four two-bit templates and both smaller seeds at each extended hit PASS')
    n=0
    for c,rows in lib.items():
        for t,m,x,v in rows:
            for q in [2000,2**31+1,2**100+3]:
                B=m-8+256*q; y=x+q*c
                for r in range(y-2,y+3):
                    hit=lookup(B,r,v,lib)
                    true=word(B,r,8)
                    assert bool(hit)==bool(true and true[0]==8)
                    if hit:assert hit[3]==true[1]
                    n+=1
    print('8-step test with exact replay and nearby states',n)
    for u in range(501697,530000,2):
        y=1;low=0
        for b in range(100):
            z=lookup(u+b,y,low,lib)
            if z:
                t,m,x,c,q=z
                length,code=word(u,1,b+8)
                assert length==b+8 and code%2**32==low*256+c
                assert word(u+b,y,8)==(8,c)
                print('online positive shift U b B y T M x c q',u,b,u+b,y,t,m,x,c,q)
                return
            bit,y=divmod(2*y,u+b+1)
            low=(2*low+bit)%2**24
            assert y
    raise ValueError('no online witness')
def test_pairs():
    n=ok=0
    for m in range(5,51):
        for x in range(1,m):
            hit=word(m,x,10)
            if not hit:continue
            h,c=hit
            for d in range(81):
                for y in range(1,m+d):
                    a=word(m+d,y,h)==(h,c)
                    assert a==(d%(1<<h)==0 and y==x+(d>>h)*c)
                    n+=1;ok+=a
    print('translation iff checks',n,'matches',ok)
def family():
    for t in [3,5,7,9,11,13,15]:
        n=1<<t
        M=n<<n;T=(2<<n)-n-1; U=M-2*n-t
        assert 5<=T<U and T%2 and U%2
        assert word(T,1,n+1)==(n+1,1)
        assert word(U,1,2*n+t)==(2*n+t,(1<<n)+1)
        assert pow(2,n,2**n+1)==2**n
        print('two-one family t',t,'suffix',n,'U bits',U.bit_length())
    assert word(23,1,369)[0]==369 and word(25,1,367)[0]==367
    for u in [23,25]:
        r=1
        for i in range(u+1,65):r=2*r%i
        assert r==10
    print('live merge U=25 -> T=23 verified at layer 64, remainder 10')
if __name__=='__main__':
    test_lib(templates())
    test_pairs()
    family()
    print('PASS')
