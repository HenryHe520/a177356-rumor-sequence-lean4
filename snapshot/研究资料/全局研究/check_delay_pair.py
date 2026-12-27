"""Two successive forced digits in the ring where B=(2,1)."""
from math import gcd
from collections import Counter,defaultdict
def ord2(x):
    assert x
    return (x&-x).bit_length()-1

def strip(x,y):
    assert x or y
    j=0
    while not (x-2*y)%4:
        x//=2
        y=(y-x)//2
        j+=1
    return j,(x-2*y)%4

def trial(a,b,d):
    # R = b/a with signed numerator. D = d can be negative.
    assert a%2 and b%2 and d%2==0 and ((1+d)*b-a)%4==0
    if a==b:return 0,None
    s=ord2(b-a)
    x=b-a
    y=-d*b//2
    j,dig=strip(x,y)
    assert (j==s)==((d*b+s*x)%(2<<s)==0)==(dig%2==1)
    if j!=s:return 0,None
    u=x>>s
    v=(y-s*(x//2))>>s
    sig=1 if (u-2*v-a)%4==0 else -1
    assert dig==(a*sig)%4
    x-=sig*a*(1<<s)
    y-=sig*a*s*(1<<(s-1))
    if x==y==0:return 2,None
    q,c=strip(x,y)
    assert q>s
    t=ord2(x) if x else None
    ok=bool(x) and (t*x-2*y)%(2<<t)==0
    assert ok==(c%2==1)
    return (2 if ok else 1),(s,q-s,sig)

def check_values():
    old=Counter()
    case=Counter()
    status=Counter()
    for d in range(0,17,2):
        for a in range(1,301,2):
            for b in range(1,301,2):
                if gcd(a,b)!=1 or (d==0 and b<=a):continue
                t=b if ((1+d)*b-a)%4==0 else -b
                ca,da=trial(a,t,d)
                cb,db=trial(t,a,-d)
                assert bool(ca)==bool(cb)
                old[d,min(ca,cb)]+=1
                if ca and cb:
                    status[ca,cb]+=1
                    if min(ca,cb)==1:
                        s,r,sig=da if ca==1 else db
                        case[(r>s)-(r<s)]+=1
    print('coefficient pairs tested',sum(old.values()))
    for d in range(0,17,2):print('d',d,'old reject, extra reject, pass',*(old[d,j] for j in range(3)))
    print('two orders',sorted(status.items()))
    print('r vs s',sorted(case.items()))
    assert trial(3,1,2)[0]==trial(1,3,-2)[0]==2
    for s in range(4,150,8):
        for a in range(1,1000,2):
            assert trial(a,a+(1<<s),0)[0]==1
    print('s=4 mod 8 verified',len(range(4,150,8))*500)

def block(n):
    parts=[(0,0)]
    for i in range(n):
        parts+=[(x+(1<<i),y+((i<<i)//2)) for x,y in parts]
    return parts

def check_trees():
    # n even, so B^n has the same ideal as 2^n
    n=8
    p=block(n)
    ident=0
    leaves=0
    for s,r in [(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)]:
        for sig in (1,-1):
            for c,d in [(2,0),(0,1)]:
                q=s+r
                x=1+sig*(1<<s)+(c<<q)
                y=sig*s*(1<<(s-1))+(d<<q)+(c*q<<(q-1))
                groups=defaultdict(list)
                for v,(a,b) in enumerate(p):
                    u0,u1=x*a,x*b+y*a
                    for u,(j,k) in enumerate(p):
                        key=((j-u0)%256,(k-u1)%256)
                        groups[key].append((u,v))
                count=0
                for group in groups.values():
                    if len(group)==1:continue
                    levels=[defaultdict(set) for i in range(n)]
                    for u,v in group:
                        m=[((u>>i)&1)-((v>>i)&1) for i in range(n)]
                        t=[m[i+s]-sig*((v>>i)&1) for i in range(n-s)]
                        ends={-2,1} if sig==1 else {-1,2}
                        for i in range(n):
                            low=v% (1<<i)
                            hit=int(i+s<n and m[i+s]!=0)
                            ext=int(i+s+r<n and t[i+r] in ends)
                            levels[i][low].add(((v>>i)&1,hit,ext))
                    for level in levels:
                        for vals in level.values():
                            assert len(vals)<=2
                    for u,v in group:
                        L1=L2=0
                        for i in range(n):
                            vals=levels[i][v%(1<<i)]
                            if len(vals)==1:continue
                            assert {e[0] for e in vals}=={0,1}
                            if i+s<n:assert sum(e[1] for e in vals)==1
                            if i+s+r<n:assert sum(e[2] for e in vals)==1
                            bit,a,b=next(e for e in vals if e[0]==(v>>i)&1)
                            L1+=1+2*(a if i+s<n else bit)
                            L2+=1+2*(b if i+s+r<n else bit)
                        assert L1+L2<=2*(n+2*s+r)
                        count+=1
                leaves+=count
                ident+=len(groups)
    print('exact residue classes',ident,'leaves in nontrivial trees',leaves)
if __name__=='__main__':
    check_values()
    check_trees()
