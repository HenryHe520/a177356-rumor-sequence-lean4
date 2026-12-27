"""Checks for the short-interval survival comparison and arbitrary input weights."""
from collections import Counter
from itertools import product
import numpy as np

def signed(a,i,kill):
    m = Counter()
    for k,x in a.items():
        for v in (2*k,2*k,2*k+i,2*k-i):
            if abs(v)<=i+1:
                m[v]+=x
    hits = m[0]
    if kill:
        m.pop(0,None)
    return m,hits

def exact():
    count = 0
    for t in range(2,24):
        live = Counter({d:1 for d in range(-t-1,t+2) if d!=0})
        full = live.copy()
        full[0]=1
        pair = Counter((x,y) for x in range(t) for y in range(t) if x!=y)
        first = 0
        for i in range(t+1,t+15):
            live,hits = signed(live,i,True)
            full,_ = signed(full,i,False)
            first = 2*first+hits
            assert full[0] >= (1<<(i-t))+first
            now = Counter()
            for (x,y),p in pair.items():
                for e in (0,1):
                    u,v=(2*x+e)%i,(2*y+e)%i
                    if u != v:
                        now[u,v] += p
            assert all(p<=live[x-y] for (x,y),p in now.items())
            assert sum(pair.values())*2-sum(now.values()) <= (i-2)*hits
            pair=now
            count += 1
    return count

def weighted():
    tests = 0
    for t in (0,2,5,9):
        for start in ([1],[1,2,0,3],[0,2,4,0,1,2]):
            for cyc in (False,True):
                p=Counter(dict(enumerate(start)))
                mod=len(start) if cyc else 0
                old=None
                for i in range(t,t+8):
                    def ac(d):
                        return sum(c*p[(j+d)%mod if mod else j+d] for j,c in p.items())
                    a = Counter({d:ac(d) for d in range(-i-1,i+2)})
                    E = sum(max(0,i-abs(d))*x for d,x in a.items())
                    M = sum(x for d,x in a.items() if abs(d)<=i)
                    assert i*M <= 3*E
                    if old is not None:
                        assert a == signed(old,i,False)[0]
                        assert E == 2*(eold+mold)
                    old,eold,mold=a,E,M
                    q=Counter()
                    mod*=2
                    for j,x in p.items():
                        for k in (2*j,2*j+i+1):
                            q[k%mod if mod else k]+=x
                    p=q
                    tests+=1
    return tests

def run(t,start,cyc,M):
    a=np.zeros(M+2)
    for k in range(t+2):
        a[k]=sum(v*start[(j+k)%len(start)] for j,v in enumerate(start)
                 if cyc or j+k<len(start))
    prev=0
    ret={}
    for i in range(t+1,M+1):
        # For 0 <= k <= i+1, old arguments are k/2 or (k+-i)/2.
        b=np.zeros(i+2)
        b[::2]=a[:len(b[::2])]
        s=i%2
        l=len(b[s::2])
        b[s::2]+=0.5*(a[i//2::-1][:l]+a[(i+1)//2:(i+1)//2+l])
        a=b
        assert a[0]>=prev
        prev=a[0]
        if i>=64 and i&(i-1)==0:
            E=i*a[0]+2*np.sum(a[1:i]*np.arange(i-1,0,-1))
            ret[i]=(a[0],E,i*a[0]/E)
    return ret

if __name__=="__main__":
    print("joint steps",exact(),"autocorrelation steps",weighted())
    M=8192
    rows=[run(t,p,c,M) for t,p,c in [(0,[1],False),(0,[1],True),
               (13,[1,2,0,3],False),(19,[1,2,1],True)]]
    print("n; kappa for exact/mod/weighted/weighted-mod; A ratio vs exact; E ratio vs exact")
    for i in rows[0]:
        a,e,k=rows[0][i]
        print(i,*[" ".join(f"{x:.9f}" for x in z) for z in [
              [r[i][2] for r in rows], [r[i][0]/a for r in rows[1:]],
              [r[i][1]/e for r in rows[1:]]]],sep=" | ")
