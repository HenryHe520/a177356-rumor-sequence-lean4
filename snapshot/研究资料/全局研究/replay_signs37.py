"""Verify every absolute checkpoint between two marks and compose the signs."""
from route import compile_local,here
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import argparse
from random import Random
from time import monotonic
from collections import defaultdict

I=ct.c_int64
A=I*12
M=353617531486
END=2071605984630
FLAG=here/'pause_replay.flag'

def check(f):
    rnd=Random(185)
    for k in range(75):
        starts=[2*rnd.randint(3,1000 if k%2 else 1<<46) for j in range(12)]
        vals=[2*rnd.randint(1,m//2) for m in starts]
        ws=[2*r-m-2 for m,r in zip(starts,vals)]
        t,w,b=A(*starts),A(*ws),A()
        h=2*rnd.randint(1,500)
        f(h,t,w,b)
        for j,(s,r) in enumerate(zip(starts,vals)):
            hit=0
            for i in range(s,s+h):
                if not i%2 and r in (2,i,(i+2)//2):hit+=1
                r=(2*r-1)%(i+1)+1
            assert w[j]==2*r-t[j]-2 and t[j]==s+h and b[j]==hit
    print("scalar comparisons",75*12,flush=True)

def run(f,start,stop,threads):
    cuts=[tuple(map(int,row.split())) for row in (here/'absolute_center37.tsv').read_text(encoding='ascii').splitlines() if row.count('\t')==1]
    cuts=[(m,y) for m,y in cuts if start<=m<=stop]
    assert cuts[0]==(start,start-2) and cuts[-1][0]==stop
    assert 10<=start<stop<1<<56 and all(not ((m|y)&1) and 0<=y<=m for m,y in cuts)
    groups=defaultdict(list)
    rows=list(zip(cuts,cuts[1:]))
    for i,((t,y),(m,z)) in enumerate(rows):
        assert t<m and y>0
        groups[m-t].append((i,t,y,m,z))
    tasks=[]
    for h,lst in sorted(groups.items(),reverse=True):
        for i in range(0,len(lst),12):
            tasks.append((h,lst[i:i+12]))
    def work(job):
        h,batch=job
        allrows=batch+[batch[-1]]*(12-len(batch))
        t=A(*(r[1] for r in allrows))
        w=A(*(r[2] for r in allrows))
        flags=A()
        for q in range(0,h,1<<26):
            if FLAG.exists():return []
            f(min(1<<26,h-q),t,w,flags)
        out=[]
        for j,(i,s,y,m,z) in enumerate(batch):
            assert t[j]==m and abs(w[j])==z and flags[j]==(y==s-2)
            out.append((i,s,m,w[j]))
        return out
    t0=monotonic()
    print("cuts",len(rows),"batches",len(tasks),"threads",threads,flush=True)
    ans=[]
    with ThreadPoolExecutor(max_workers=threads) as pool:
        for j,res in enumerate(pool.map(work,tasks)):
            if not res:
                print("stopped by flag",flush=True)
                return
            ans.extend(res)
            if not j%4:print("batches done",j+1,"seconds",round(monotonic()-t0,2),flush=True)
    assert len(ans)==len(rows)
    path=here/f"replay_signs_{start}_{stop}.tsv"
    sign=-1
    with path.open('w',encoding='ascii',newline='\n') as out:
        for j,(i,s,m,v) in enumerate(sorted(ans)):
            assert j==i
            z=sign*v
            assert (m+2+z)%4==0
            x=(m+2+z)//2
            assert 1<=x<=m
            print(s,m,v,x,sep='\t',file=out)
            if not z:print("center",m,x,flush=True)
            if x in (m,2):print("mark",m,x,"strict-positive",flush=True)
            sign=1 if z>0 else -1
    print("checked",stop-start,"steps in",round(monotonic()-t0,2),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--start',type=int,default=M)
    p.add_argument('--end',type=int,default=END)
    p.add_argument('--threads',type=int,default=4)
    a=p.parse_args()
    with compile_local('signed_blocks37',('-march=native',)) as lib:
        f=lib.orient_blocks
        f.argtypes=[I,ct.POINTER(I),ct.POINTER(I),ct.POINTER(I)]
        f.restype=None
        check(f)
        run(f,a.start,a.end,a.threads)
