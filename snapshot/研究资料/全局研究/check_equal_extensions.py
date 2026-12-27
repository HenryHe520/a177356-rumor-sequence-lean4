"""Exact count of finite equal-weight successors and false larger prefixes."""
from itertools import product
from collections import Counter

def kernel(n,m):
    # value at d >= 0, with common denominator 2**(m-n)
    w = [1]+[0]*(m+1)
    for i in range(m,n,-1):
        def v(k):
            return w[abs(k)] if abs(k)<len(w) else 0
        w = [2*v(2*d)+v(2*d+i)+v(2*d-i) for d in range(i+1)]
    return w

def weights(n):
    a=[0]
    for i in range(1,n+1):
        a=[2*x+i*b for x in a for b in (0,1)]
    return a

def direct():
    z=0
    for n in range(1,11):
        for m in range(n,2*n+1):
            p=[0]
            for i in range(n+1,m+1):
                p=[2*x+i*b for x in p for b in (0,1)]
            c=Counter(p)
            w=kernel(n,m)
            for d in range(n+4):
                k=sum(v*c[x+(d<<(m-n))] for x,v in c.items())
                assert k == (w[d] if d<len(w) else 0)
                assert k<=w[0]
                z+=1
    return z

def ghosts():
    total=two=0
    example=None
    for t in range(2,25):
        for start in range(1,t):
            b=[]
            v=start
            for n in range(t+1,t+301):
                x,v=divmod(2*v,n)
                if v==0: break
                b.append(x)
                total+=1
                near=[]
                for s in range(max(t+1,n-n.bit_length()),n+1):
                    if b[s-(t+1)]: continue
                    d=s
                    for i in range(s+1,n+1):
                        d=2*d-i*b[i-(t+1)]
                    if d<=n+1:
                        assert d>=v+(1<<(n-s))
                        near.append((s,d))
                assert len(near)<=2
                if n-t<=10:
                    f=[0]
                    for i in range(t+1,n+1):
                        f=[2*x+i*y for x in f for y in (0,1)]
                    a=int("".join(map(str,b)),2)
                    all_near=[(x,f[x]-f[a]) for x in range(a+1,1<<(n-t)) if abs(f[x]-f[a])<=n+1]
                    assert sorted(d for x,d in all_near)==sorted(d for s,d in near)
                if len(near)==2:
                    two+=1
                    if (t,start,n)==(8,4,12): example=near
    assert example==[(9,10),(12,12)]
    print("positive greedy prefixes",total,"two candidates",two,"example at (8,4,12)",example)

def ratios():
    for n in [8,16,32,64,128,256,512]:
        w=kernel(n,2*n)
        vals=[(x*(n+2)/((n+2-d)*w[0]),d) for d,x in enumerate(w)]
        assert max(vals)[0] <=4
        print("n",n,"min and max relative to triangle",min(vals),max(vals))
    print("w(12->24) at 0,10,12",[kernel(12,24)[i] for i in (0,10,12)])

if __name__=="__main__":
    print("exact shift checks",direct())
    ghosts()
    ratios()
