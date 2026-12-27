"""Forward-closed targets for dyadic truncations. Exact finite tests of the geometric bounds."""
from fractions import Fraction as F
from itertools import product
from math import log
from pathlib import Path
from random import Random
from collections import deque
stop=Path(__file__).with_name('pause_replay.flag')
def move(i,x,e):return (2*x+e)%i
def greedy(i,x,e):
    a=2*x+e
    return a-i*(a>=i)
def endpoints(s,A):
    for c in A:yield move(s+1,c,0)
def gap_list(s,pts):
    a=sorted(pts)
    return [b-c for c,b in zip(a,a[1:]+[a[0]+s])] if a else []
def delta(i,x,y):return min(abs(x-y),i-abs(x-y))
def close(i,A,h):
    D=(h+2)<<h
    return max((sum(r!=x and delta(i,r,x)<=D for x in A) for r in A),default=0)
def targets(t,m,R,seed,mode):
    rng=Random(seed)
    A=set()
    for i in range(t,m+1):
        A=set(endpoints(i-1,A))
        while len(A)<R:
            if mode=="random":z=rng.randrange(i)
            elif mode=="zero":z=next(j for j in range(i) if j not in A)
            elif mode=="top":z=next(j for j in range(i-1,-1,-1) if j not in A)
            else:
                b=next(iter(A),i//4)
                z=next((b+j)%i for j in range(i) if (b+j)%i not in A)
            A.add(z)
        yield A

def check_distances():
    tests=0
    for L in (24,36,60,96):
        w=L//8
        t=(1<<L)+913
        for mode in ("random","zero","top","near"):
            for R in (3,9,17):
                C=list(targets(t,t+2*w,R,L,mode))
                C[0]={t-1,0,1}
                for j in range(1,len(C)):C[j].update(endpoints(t+j-1,C[j-1]))
                for k in range(w,2*w+1):
                    g=gap_list(t+k,C[k])
                    for h in range(1,w+1):
                        b=0
                        cap=2*((h+2)*(1<<h)+2)
                        for j in range(w+1):
                            u=close(t+k-j,C[k-j],h)
                            n=1<<j
                            assert n*u<=sum(min(n,d) for d in g if d<=cap*n)
                            b+=u
                            tests+=1
                        assert b<=(cap.bit_length()+2)*len(g)
                    loss=F(0)
                    for j in range(w+1):
                        i=t+k-j
                        loss+=sum(F(1,i+2-x) for x in C[k-j] if i+2-x<=1<<(L//2))
                    assert loss<=2*len(g)
    print("gap inequalities",tests,flush=True)

def exact(t,m,C,initial):
    p=initial[:]
    ev=[]
    for i in range(t,m+1):
        a=[0]*(i+2)
        for x,v in enumerate(p):
            for e in (0,1):
                y=greedy(i,x,e)
                if y not in C[i-t]:a[y]+=v
        p=a
        ev.append(sum(p))
    return ev

def small():
    count=runs=0
    for t in (4,7,10):
        m=t+7
        for S in ({0},{m-1},{0,1,3,5,m-2},set(range(0,m,2)),set(range(m))):
            B=[S]
            for i in range(m,t,-1):
                B.insert(0,{r for r in range(i-1) if move(i,r,0) in B[0]})
            for R in (1,2,3,4):
                C=[]
                for i,A in enumerate(B,t):
                    Z=set(endpoints(i-1,C[-1])) if C else set()
                    assert Z<=A
                    Z.update(sorted(A-Z)[:R-len(Z)])
                    assert len(Z)==min(R,len(A))
                    C.append(Z)
                den=t+1
                valid=[0]*(m+1-t)
                for z in range(t+1):
                    for digits in product((0,1),repeat=m+1-t):
                        x=z;prev=hit=False
                        for i,e in enumerate(digits,t):
                            x=greedy(i,x,e)
                            here=x in C[i-t]
                            if prev and not e:assert here
                            if here and not (prev and not e):hit=True
                            prev=here
                            valid[i-t]+=int(not hit)
                        count+=1
                sizes=exact(t,m,C,[1]*den)
                assert valid==[u<<(m-i) for i,u in enumerate(sizes,t)]
                runs+=1
    print("small complete input trees",runs,"inputs",count,flush=True)

def short():
    checked=0
    for i in (129,371,4027,10009):
        for h in range(1,8):
            if 4<<h>=i-h:continue
            for x in range(0,i-h,max(1,(i-h)//48)):
                v=x
                for j in range(i-h+1,i+1):v=move(j,v,0)
                for U in range(1,1<<h):
                    y=x
                    for j in range(i-h+1,i+1):
                        y=move(j,y,(U>>(i-j))&1)
                    assert 0<delta(i,v,y)<=(h+2)<<h
                    checked+=1
    print("nonzero input versus zero",checked,flush=True)
def main():
    small()
    short()
    check_distances()
    t=384;m=3072
    for mode in ("top","zero","near","random"):
        if stop.exists():return
        R=4
        C=list(targets(t,m,R,230,mode))
        # The input before i=t is uniform on ordinary representatives at t-1.
        Z=exact(t,m,C,[1]*(t-1))[-1]
        p=F(Z,(t-1)<<(m+1-t))
        print("mode",mode,"cap",R,"range",t,m,"prob",round(float(p),10),
              "negative-log",round(-log(float(p)),8),
              "half sum",round(sum(len(A)/i/2 for i,A in enumerate(C,t)),8),flush=True)
    print("OK")
if __name__=="__main__":main()
