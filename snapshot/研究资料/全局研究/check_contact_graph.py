"""U,V,Z contacts of all even-layer 2 starts. No extrapolation beyond limit."""
from collections import Counter
import ctypes as ct
import sys
from route import compile_local

U=ct.c_uint32
names="-UVZ"


def build(lib,limit):
    assert limit%2==0 and 4<=limit<2**30
    n=limit//2
    a=U*(n+1)
    edge=a()
    peak=U()
    f=lib.event_graph
    f.argtypes=[U]+[ct.c_void_p]*5
    f.restype=ct.c_uint64
    work=f(n,a(),a(),edge,(U*(3*(n+1)))(),ct.byref(peak))
    return edge,peak.value,work


def slow(s,limit):
    x=2
    for i in range(2*s+1,limit+1):
        x=2*x%i
        if x<=2:
            return 4*((i+1)//2)+(3,1,2)[x]
    return 0


def reverse_first(n, contact):
    """Backward preimages of n with no intermediate visits to 0,1,2."""
    assert n>=6 and n%2==0
    states=[{'U':1,'V':n//2+1,'Z':n//2}[contact]]
    hits=[]
    layers=0
    for m in range(n-1,4,-1):
        if not states: break
        layers+=1
        prev=[]
        for y in states:
            if m%2:
                parents=((y+(y&1)*m)//2,)
            elif y%2:
                parents=()
            else:
                parents=(y//2,(y+m)//2)
            for x in parents:
                if x==2 and (m-1)%2==0: hits.append(m-1)
                if 3<=x<m-1: prev.append(x)
        states=prev
    return hits,layers


def analyze(edge):
    n=len(edge)-1
    mask=bytearray(n+1)
    labels=Counter()
    ends=Counter()
    lag={}
    for s,val in enumerate(edge):
        if not val:
            continue
        j,t=divmod(val,4)
        assert 2<=s<j<=n and t
        mask[j] |= 1 << (t-1)
        labels[names[t]]+=1
        ends[j]+=1
        lag.setdefault(j,2*(j-s))
    def pattern(m):
        return ''.join(names[i] for i in range(1,4) if m & (1 << (i-1)))
    print("sources reaching next contact",sum(labels.values()),dict(sorted(labels.items())))
    print("distinct targets",len(ends),dict(sorted(Counter(pattern(mask[j]) for j in ends).items())))
    for m in [1,2,4,6,3,5,7]:
        a=[j for j in ends if mask[j]==m]
        if a:
            j=max(a,key=lag.get)
            print(pattern(m),"sources",sum(ends[y] for y in a),"max indegree",max(ends[y] for y in a),
                  "max lag",lag[j],"at",j*2,"largest lag/sqrt(target)",round(max(lag[y]/(2*y)**.5 for y in a),4))
    for t in [2,3]:
        bit=1 << (t-1)
        # Arbitrary pure incoming run vs every predecessor including earlier ones.
        bad=bytearray(n+1)
        run=bytearray(n+1)
        cnt,good=Counter(),Counter()
        best,c_best=[],[]
        witness={}
        pred={}
        for s,val in enumerate(edge):
            if run[s]:
                cnt[run[s]]+=1
                if not bad[s]:
                    good[run[s]]+=1
                if run[s]>len(best)-1 or (not bad[s] and run[s]>len(c_best)-1):
                    a=[2*s]
                    while a[-1]//2 in pred:
                        a.append(2*pred[a[-1]//2])
                    if run[s]>len(best)-1:
                        best=a[::-1]
                        witness[run[s]]=a[::-1]
                    if not bad[s] and run[s]>len(c_best)-1:
                        c_best=a[::-1]
            if not val:continue
            j,y=divmod(val,4)
            if y!=t or bad[s]:
                bad[j]=1
            if mask[j]==bit and run[s]+1>run[j]:
                run[j]=run[s]+1
                pred[j]=s
        print(names[t],"local",dict(sorted(cnt.items())),"full ancestry",dict(sorted(good.items())))
        print("local example",witness[max(witness)] if witness else [],"full example",c_best)

if __name__ == '__main__':
    with compile_local("even_contact_graph") as lib:
        for limit in [4,8,60,120,1200,6000]:
            a,p,w=build(lib,limit)
            for s in range(2,len(a)):
                assert a[s]==slow(s,limit)
        got={}
        for s,v in enumerate(a):
            if v: got.setdefault((2*(v//4),names[v%4]),[]).append(2*s)
        for n in range(6,6001,2):
            for t in "UVZ":
                assert sorted(reverse_first(n,t)[0])==got.get((n,t),[])
        print("checked individual starts and all reversed targets through 6000",flush=True)
        for n in (131180,131520,131862):
            rec=[]
            for t in "UVZ":
                hits,level=reverse_first(n,t)
                rec.append((t,hits,level))
                for s in hits: assert slow(s//2,n)==2*n+names.index(t)
            print("independent reverse, layer, hits and search depths",n,rec,flush=True)
        for lim in map(int,sys.argv[1:]):
            edge,p,w=build(lib,lim)
            print("limit",lim,"peak live groups",p,"two-step updates",w,flush=True)
            analyze(edge)
            del edge
