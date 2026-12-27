"""Check the finite walk and extremal inequalities used for the amplitude argument."""
from itertools import product
from random import Random
rng=Random(291)
count=exceptions=0
for k in range(2,14):
    for _ in range(100):
        n=rng.randrange(100,600)
        h=[rng.randrange(k+1) for _ in range(n)]
        y=[0]
        for i in range(n):
            y.append(y[-1]+rng.randrange(-1,2))
        eps=rng.randrange(1,8)
        bad=set(j for j in range(n-2*k) if h[j]==0 or
                 (y[j+2*h[j]]-y[j])*10 < -eps*h[j])
        for _ in range(50):
            u,v=sorted(rng.sample(range(n-2*k),2))
            peak=max(y[u:u+2*k+1])
            j=y.index(peak,u,u+2*k+1)
            loss=0
            while j<v:
                if j in bad:
                    j+=1
                    loss+=10
                    exceptions+=1
                else:
                    loss+=eps*h[j]
                    j+=2*h[j]
            assert j<=v+2*k and 10*(peak-max(y[v:v+2*k+1]))<=loss
            count+=1
print("walks",count,"bad steps",exceptions)
counts=[0,0,0]
for k in range(2,7):
    for A in product((-1,0,1), repeat=2*k):
        if sum(A): continue
        y=[0]
        for b in A*2: y.append(y[-1]+b)
        spread=max(y)-min(y)
        assert spread<=k
        counts[0]+=1
        counts[1]+=int(spread==k)
        if all(any(b<0 for b in (A*2)[j+k:j+2*k]) for j in range(2*k)
               if y[j]==max(y)):
            assert spread<k
            counts[2]+=1
print("periodic arrays, equality, descent before every peak",*counts)
