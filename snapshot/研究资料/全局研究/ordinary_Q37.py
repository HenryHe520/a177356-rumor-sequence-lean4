"""Check the 4053 signed ledger cuts as independent ordinary absorbing walks."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import argparse
import ctypes as c
import random
from time import monotonic
from route import compile_local,here

Z,H,J,K,Q=2071605984630,8222637803616,9242825947646,19150097643616,19464741184734
FLAG=here/"pause_replay.flag"
I=c.c_longlong
V=I*24

def cuts():
    pairs=[]
    a=Z
    x=2
    for lo,hi in [(Z,H),(H,J),(J,Q)]:
        path=here/f"replay_signs_{lo}_{hi}.tsv"
        for line in path.read_text(encoding="ascii").splitlines():
            t,u,local,y=map(int,line.split())
            assert t==a and 0<t<u and not (t|u|x|y)&1 and 2<=x<=t and 2<=y<=u
            assert abs(local)==abs(2*y-u-2) and local!=0
            assert y!=u or u==Q
            assert (y==2)==(u in (H,J,K))
            for start,end in [(x,y),(t+2-x,u+2-y)]:
                pairs.append((t,start,u,end%u))
            x=y
            a=u
        assert a==hi
    assert len(pairs)==8106
    return pairs

def test(f):
    r=random.Random(177356)
    count=0
    for k in range(140):
        idx=[2*r.randint(4,10**14 if k%3 else 80) for _ in range(24)]
        res=[i if j%6==0 else 0 if j%6==1 else 2*r.randint(1,i//2) for j,i in enumerate(idx)]
        steps=r.randint(1,200)
        t=V(*idx); w=V(*res)
        f(steps,t,w)
        for i,x,m,y in zip(idx,res,t,w):
            assert m==i+2*steps
            for l in range(i+1,m+1):
                x=2*x%l
            assert x==y
            count+=1
    print("ordinary scalar comparisons",count,flush=True)

def run(f,threads):
    sample=cuts()
    groups=defaultdict(list)
    out=here/"absolute_ordinary_Q37.tsv"
    done=set()
    if out.exists():
        for line in out.read_text(encoding="ascii").splitlines():
            a,x,b,y,last=map(int,line.split())
            assert last>0 and 2*(2*last%(b-1))%b==y
            done.add((a,x,b,y))
    assert done<=set(sample)
    for p in sample:
        a,x,b,y=p
        if p not in done:groups[(b-a)//2].append(p)
    queue=[]
    for l,part in sorted(groups.items(),key=lambda p:p[0]):
        part.sort(key=lambda r:r[3]!=0)
        queue.extend((l,part[j:j+24]) for j in range(0,len(part),24))
    print("pairs of paths",len(sample)//2,"resume",len(done),"batches",len(queue),"threads",threads,flush=True)
    start=monotonic()
    def job(task):
        length,batch=task
        pad=batch+[batch[-1]]*(24-len(batch))
        t=V(*(p[0] for p in pad))
        w=V(*(p[1] for p in pad))
        for j in range(0,length-1,1<<25):
            if FLAG.exists():return []
            f(min((1<<25),length-1-j),t,w)
        ans=[]
        for r,i,x in zip(batch,t,w):
            a,y,b,z=r
            assert i==b-2 and 0<x<i,(r,i,x)
            assert 2*(2*x%(b-1))%b==z,(r,i,x)
            ans.append((*r,x))
        return ans
    with ThreadPoolExecutor(max_workers=threads) as pool, out.open("a",encoding="ascii",newline="\n") as fp:
        for j,batch in enumerate(pool.map(job,queue)):
            if not batch:
                print("paused",flush=True)
                return
            for r in batch:
                print(*r,sep="\t",file=fp)
                done.add(r[:4])
                if not r[3]: print("death",*r,flush=True)
            fp.flush()
            if j%5==0:print("done",len(done),"seconds",round(monotonic()-start,2),flush=True)
    assert done==set(sample)
    print("ordinary both orientations",len(done),"total steps",sum(p[2]-p[0] for p in sample),flush=True)
    for n in (Z,H,J,K):
        print("a",n-1,Q-n+1)

if __name__=="__main__":
    opts=argparse.ArgumentParser()
    opts.add_argument("--threads",type=int,default=4)
    opts.add_argument("--test-only",action="store_true")
    a=opts.parse_args()
    with compile_local("ordinary_Q37",("-march=native",)) as lib:
        f=lib.compare_even
        f.argtypes=[I,c.POINTER(I),c.POINTER(I)]
        f.restype=None
        test(f)
        if not a.test_only:run(f,a.threads)
