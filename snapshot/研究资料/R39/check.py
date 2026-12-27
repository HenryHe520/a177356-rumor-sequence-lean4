"""R39 exact enumeration and independent small-layer checks. No dependencies."""
from collections import Counter,defaultdict
def run(t,x,h):
    for m in range(t+1,t+h+1):x=2*x%m
    return x
def inverse(m,rs,h):
    for i in range(h):
        n=m-i
        rs={z//2 for r in rs for z in (r,r+n) if z%2==0 and 0<z//2<n-1}
        if not rs:break
    return rs
def depth(m,g,h):
    rs={m+2-g}
    for i in range(h):
        rs=inverse(m-i,rs,1)
        if not rs:return i+1
    return 0
def S(c):
    return sum(i*(c&(1<<i)) for i in range(11))
def tail(c):return (c^(c+1)).bit_length()-1
def box(q,x):
    a,b=1024*q-5,256*q-1
    return (x,x+b,x+a,x+a+b)
def census():
    words=defaultdict(list)
    for c in range(2048):words[S(c)%2048].append(c)
    assert Counter(map(len,words.values()))==Counter({8:164,16:46})
    print('formal code histogram',sorted(Counter(map(len,words.values())).items()))
    invalid={}
    for i in range(2,13):
        g=1<<i
        cs=words.get((2-g)%2048,[])
        bad=[c for c in cs if 3*(1<<tail(c))>g]
        if bad:
            invalid[g]=bad
            print('gap',g,'formal',len(cs),'invalid codes',bad)
    assert invalid=={8:[763,1019,1787,2043],512:[255,511,1279,1535],2048:[1023,2047],4096:[2047]}
    for q in (4,5,6,17,23,64,122):
        m=2048*q;t=m-11
        actual=defaultdict(set)
        for x in range(1,t):
            r=run(t,x,11)
            if r:actual[r].add(x)
        assert Counter(map(len,actual.values()))==Counter({4:2,8:164*q-2,14:1,15:1,16:46*q-3})
        assert actual[m-6]==set(box(q,763*q-3))
        assert actual[m-510]==set(box(q,255*q-1))
        for r,orig in actual.items():
            exact={((m*c-S(c)+r)//2048) for c in words[r%2048] if m+2-r>=3*(1<<tail(c))}
            assert orig==exact
        print('q',q,'positive targets',len(actual),'distribution',sorted(Counter(map(len,actual.values())).items()))
def descent():
    total=0
    for t in range(53,8192,32):
        b=(t+3)//8;a=4*b-1
        V={run(t-5,y,5) for y in range(1,t-5)}
        assert V-{0}=={y for y in range(1,t) if y%4 in (0,3) and y not in (t-2,t-14)}
        for x in range(1,3*b-2):
            if b<=x<2*b:continue
            y=(x,x+b,x+a+b,x)[x%4]
            assert y in V
            assert len({run(t,z,3) for z in (x,x+b,x+a,x+a+b)})==1
            total+=1
        assert {run(t,y,3) for y in range(1,t)}=={run(t,y,3) for y in V}
    print('canonical quartets',total,'all five-layer lifts and three-step mergers PASS')
    R={-sum((2037-i)*(c&(1<<i)) for i in range(6))%64 for c in range(64)}
    bad=[x for x in range(64) if not R.intersection((x+d)%64 for d in (0,-1,-5,-6))]
    assert bad==[10,15,22,27,34,39,46,51]
    print('six-step classes',sorted(R),'barrier bases',bad)
    for q,g,x in [(23,8,763*23-3),(17,512,255*17-1)]:
        assert x%64 in bad and not inverse(q*2048,{q*2048+2-g},17)
def history():
    ok=[]
    for i in range(256):
        m=2048*(1024+i)
        e=[depth(m,g,19) for g in (8,512)]
        if all(e):ok.append(i)
    assert len(ok)==23 and 17 in ok
    print('19-step double exclusion q mod 256',ok)
    for q,h in [(17,19),(122,35)]:
        e=[depth(q*2048+(4<<h),g,h) for g in (8,512,2048,4096)]
        print('q',q,'depths (0=unresolved)',e)
        if q==122:assert e==[17,35,35,35]
def families():
    for d,v in [(3,41),(9,47)]:
        # q = -v (mod 64) is 23 or 17; a member with no sixth ancestor.
        for k in (0,1):
            j=2048*(v+64*k)-2
            q=(1<<(j+d-11))-(v+64*k)
            m=2048*q
            x=763*q-3 if d==3 else 255*q-1
            assert x%64 in (10,15,22,27,34,39,46,51)
            assert (1<<(j+d))==m+j+2
            assert (1<<(j-1+d))<m+j-1
            a=box(q,x)
            assert set(a)==inverse(m,{m+2-(1<<d)},11)
            assert all(run(m-11,w,11)==m+2-(1<<d) for w in a)
            assert 2*(m+j+1-(1<<(j+d-1)))==m+j
            print('constructed d',d,'j',j,'q bits',q.bit_length(),'q mod 64',q%64)
    for d in (3,9):
        j=2046;m=(1<<(j+d))-j-2
        r=m+2-(1<<d)
        for i in range(1,j+1):
            r=2*r%(m+i)
            assert (r==0)==(i==j)
        print('full direct terminal replay d',d,'length',j)
def window25():
    M=10240
    enders={4288:6859,6848:10955}
    assert inverse(M+12,{0},12)==set()
    assert inverse(M+14,{0},14)==set(enders)
    for r,w in enders.items():
        origins=sorted(inverse(M,{r},11))
        assert len(origins)==8
        for x in origins:
            z=x;code=0
            for i in range(1,26):
                bit,z=divmod(2*z,M-11+i)
                code=2*code+bit
                if i==11:assert z==r
                assert (z==0)==(i==25)
            assert code%(1<<14)==w
            for k in (1,2,101,1<<100):
                m=M+(k<<25)
                z=x+k*code
                assert 0<z<m-11
                for i in range(1,26):
                    bit,z=divmod(2*z,m-11+i)
                    assert bit==((code>>(25-i))&1)
                    if i==11:assert z==r+(k<<11)*w
                    assert (z==0)==(i==25)
        print('25-step lift',r,w,origins)
    for a in range(11,19):
        m=1<<a
        assert all(not inverse(m+i,{0},i) or
                   all(x%2 for x in inverse(m+i,{0},i)) for i in range(1,a))
    print('delay checks: M=2^a, a=11..18 PASS')
if __name__=='__main__':
    census()
    descent()
    history()
    families()
    window25()
    print('PASS')
