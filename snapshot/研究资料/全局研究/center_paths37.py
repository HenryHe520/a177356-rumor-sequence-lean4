"""Independent signed paths from earlier odd starts to C. Count centers only."""
from route import compile_local,here
import ctypes as ct
from random import Random
from time import monotonic
import argparse
I=ct.c_int64
A=I*12
C=212089391806
T=137438953452
FLAG=here/'pause_replay.flag'
LANES=[106044695904,49506294312,162583097496,40042114504,172047277304,21576074526,190513317282]

def check(f):
    rnd=Random(191)
    for k in range(112):
        starts=[2*rnd.randint(3,1000 if k%2 else 1<<46) for j in range(12)]
        vals=[rnd.randint(1,m) for m in starts]
        ws=[2*r-m-2 for m,r in zip(starts,vals)]
        t,w,b=A(*starts),A(*ws),A()
        h=2*rnd.randint(1,500)
        f(h,t,w,b)
        for j,(s,r) in enumerate(zip(starts,vals)):
            hit=0
            for i in range(s,s+h):
                hit+=2*r==i+2
                r=(2*r-1)%(i+1)+1
            assert w[j]==2*r-t[j]-2 and t[j]==s+h and b[j]==hit
    print("scalar comparisons",112*12,flush=True)

def run(f,offset=0,late=0):
    # Deliver all paths to the same endpoint. An unstarted lane is discarded on initialization.
    base=1<<36
    seeds=[(base+i*(1<<32),1) for i in range(0,16,2)]+[(base+i*(1<<32),3) for i in (1,5,9,13)]
    if late:
        rng=Random(late)
        seeds=[(T-(12-j)*(1<<31),2*rng.randrange(1<<35)+1) for j in range(12)]
    if offset:
        seeds=[(m,min(m-1,v+offset)) for m,v in seeds]
    begin=min(m for m,v in seeds)
    assert all(m%2==0 and 1<=r<m<=T and r%2 for m,r in seeds)
    t=A(*([begin]*12)); w=A(*([-begin]*12)); count=A()
    print('seeds',seeds,flush=True)
    tic=monotonic()
    s=last=begin
    while s<C:
        if FLAG.exists():
            print("pause requested",flush=True)
            return
        end=min(C,s+(1<<27))
        for j,(m,r) in enumerate(seeds):
            if m==s:
                w[j]=2*r-m-2
                count[j]=0
            if s<m<end:end=m
        f(end-s,t,w,count)
        assert all(i==end for i in t)
        s=end
        if s-last>=1<<33 or s==C:
            print("state",s,list(w),list(count),round(monotonic()-tic,2),flush=True)
            last=s
    for j,(m,r) in enumerate(seeds):
        v=(C+2+w[j])//2
        print("path",m,r,"end",v,"lane",LANES.index(v),"centers",count[j]+(w[j]==0),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--late',type=int,default=0)
    args=p.parse_args()
    with compile_local('center_blocks37',('-march=native',)) as lib:
        f=lib.center_blocks
        f.argtypes=[I,ct.POINTER(I),ct.POINTER(I),ct.POINTER(I)]
        f.restype=None
        check(f)
        run(f,args.offset,args.late)
