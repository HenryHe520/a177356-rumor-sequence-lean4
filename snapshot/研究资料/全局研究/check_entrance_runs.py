"""Cross-boundary input changes, common tails and entrance runs."""
from random import Random
from collections import Counter


def reflect(s, x, y, e):
    assert 0 <= x < y < s
    m = s+1
    f = (e+m)%2
    a = x+(m+e-f)//2
    b = y-(m+f-e)//2
    assert a-b == m-(y-x) and 0 <= b < a < s
    assert 2*a+f == 2*x+e+m
    assert 2*b+f == 2*y+e-m
    return a, b, f


def check_edges():
    total=0
    for s in range(8,251):
        for x in range(s//6):
            for y in range(s-s//6,s):
                for e in range(2):
                    reflect(s,x,y,e)
                    total+=1
    counts=Counter()
    for s in [101, 116, 137, 173, 241, 399]:
        for d in range(1,5):
            if (d+2)*(1<<d) >= s//2: continue
            t=s-d
            v=[]
            for x in range(t):
                for E in range(1<<d):
                    z=x
                    for u in range(1,d+1):
                        z=(2*z+((E>>(d-u))&1))%(t+u)
                    v.append(z)
            for i,z in enumerate(v):
                for y in v[i+1:i+(2<<d)]:
                    D=abs(y-z)
                    bound=(2+d)*(1<<d)
                    assert D and min(D,s+1-D) <= bound+1
                    counts[D > s//2]+=1
                    if D>s//2: reflect(s,min(z,y),max(z,y),0)
    print("edge reflections",total,"near pairs",counts[False],"wrap pairs",counts[True])


def beginnings():
    rng=Random(177356)
    total=nv=nj=nr=0
    max_delay=4
    for t,n,H in [(229,10,3),(313,9,4),(411,9,2),(449,10,1),(555,9,0)]:
        c=[rng.randrange(2) for _ in range(n+max_delay+1)]
        z=[rng.randrange(t)]
        for i in range(1,len(c)): z.append((2*z[-1]+c[i])%(t+i))
        B=[]
        for i in range(n+1):
            B.append(set())
            for r in range(t+i):
                y=r
                for j in range(i+1,i+H+1):
                    y=(2*y+c[j])%(t+j)
                if y==z[i+H]: B[-1].add(r)
        sz=list(map(len,B))
        for i in range(n):
            for x in B[i]:
                for e in [0,1]:
                    y=(2*x+e)%(t+i+1)
                    assert (y in B[i+1]) == (e==c[i+1])
        J=[0]*(n+1)
        mass=[1]*t
        cnt=[0]*(n+1)
        for i in range(1,n+1):
            out=[0]*(t+i)
            for r,count in enumerate(mass):
                for e in [0,1]:
                    a=(2*r+e)%(t+i)
                    out[a]+=count
                    if r not in B[i-1] and a in B[i]: cnt[i]+=count
            mass=out
        for x in range(t):
            for w in range(1<<n):
                p=x
                q=p in B[0]
                last=0 if q else None
                for i in range(1,n+1):
                    e=(w>>(i-1))&1
                    a=(2*p+e)%(t+i)
                    active=a in B[i]
                    if active:
                        nv+=1
                        assert last is None or i-last > 2 or (q and e==c[i])
                        if not q:
                            J[i]+=1
                            nj+=1
                        last=i
                    if q:
                        assert active == (e==c[i])
                        nr+=1
                    q,p=active,a
                total+=1
        assert J == [v<<(n-i) for i,v in enumerate(cnt)]
        print("t",t,"H",H,"sizes",sz,"entrances",sum(J))
    print("full input paths",total,"contacts",nv,"entrances",nj,"continuation tests",nr)


if __name__=="__main__":
    check_edges()
    beginnings()
