"""Full ordinary absorbing image from R; carry counts of distinct R-values and witnesses."""
import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
from random import Random
from time import monotonic
import argparse
import numpy as np
from route import compile_local,here
from check_lifted_layer import load_list
from check_extended_layer import PAUSE
from transport_orientations38 import T,S37,M,V1,V2,V3,Z,H,J,anchors
R=T+82844
SIZE=13257845
checkpoint=here/"live38_checkpoint.npz"


def engine(lib):
    f=lib.direct_jump
    f.argtypes=[ct.c_int64]*3+[ct.c_void_p]
    f.restype=None
    return f


def advance(f,m,e,y,pool,threads):
    assert len(y) and y.dtype==np.int64 and y.flags.c_contiguous
    assert not (m|e)&1 and 0<m<e<1<<53 and y.min()>=0 and y.max()<m//2
    def job(piece):
        lo,hi=piece
        # Each check costs at most 2^26 two-step updates including padded lanes.
        while lo<hi:
            count=min(hi-lo,1<<16)
            jump=(1<<26)//((count+15)//16*16)
            i=m//2
            while i<e//2:
                if PAUSE.exists():raise InterruptedError()
                length=min(jump,e//2-i)
                f(i,count,length,y.ctypes.data+8*lo)
                i+=length
            lo+=count
    chunk=(len(y)+threads-1)//threads
    if len(y)>=16*threads:chunk=(chunk+15)//16*16
    list(pool.map(job,[(i,min(len(y),i+chunk)) for i in range(0,len(y),chunk)]))
    assert y.min()>=0 and y.max()<e//2


def collect(y,src,wt):
    # Retain an actual R-layer input for every distinct positive image.
    order=np.argsort(y,kind="stable")
    yy=y[order]
    pos=np.r_[0,1+np.flatnonzero(yy[1:]!=yy[:-1])]
    mass=np.add.reduceat(wt[order],pos)
    if yy[0]==0:
        pos=pos[1:]
        mass=mass[1:]
    return yy[pos],src[order[pos]],mass


def check(f,pool,threads):
    rng=Random(395231)
    starts=work=0
    for m in list(range(4,106,2))+[R-2,R,T,M,1<<45]:
        for length in (1,4,27,98,214):
            a=list(range(m//2)) if m<500 else [0,1,m//2-1,m//4]+[rng.randrange(m//2) for _ in range(159)]
            y=np.array(a,dtype=np.int64)
            advance(f,m,m+2*length,y,pool,threads)
            ends=[]
            for x in a:
                v=2*x
                for t in range(m+1,m+2*length+1):v=2*v%t
                assert v%2==0
                ends.append(v//2)
            assert ends==list(y)
            b,src,wt=collect(y,np.arange(len(y)),np.ones(len(y),dtype=np.int64))
            assert b.tolist()==sorted(set(ends)-{0})
            for d,s,w in zip(b,src,wt):assert ends[s]==d and ends.count(d)==w
            starts+=len(a)
            work+=len(a)*2*length
    print("checked ordinary starts",starts,"single steps",work,flush=True)


def seed():
    n,c,a=load_list(here/"lift38_seed.bin",T)
    assert 2*n==R and c*2-1==SIZE
    lo=np.frombuffer(a,dtype=np.int64).copy()
    assert lo.min()>0 and lo.max()<(n+1)/2 and np.count_nonzero(lo==256)==1
    y=np.concatenate((lo,n+1-lo[lo!=256]))
    assert y.min()>0 and y.max()<n and len(np.unique(y))==SIZE
    return R,y,y.copy(),np.ones(len(y),dtype=np.int64)


def store(m,y,src,wt):
    if len(y)>1_500_000:return
    tmp=checkpoint.with_suffix(".tmp")
    with tmp.open("wb") as fp:np.savez(fp,m=m,y=y,src=src,wt=wt)
    tmp.replace(checkpoint)
    if m in anchors:
        table=here/("live38_"+str(m)+".tsv")
        with table.open("w",encoding="ascii",newline="\n") as out:
            print("layer\tvalue\tseed_layer\tseed_value\tcount_at_R",file=out)
            for x,s,w in zip(y,src,wt):
                print(m,2*x,R,2*s,w,sep="\t",file=out)

def main(f,pool,threads,end,resume):
    if resume:
        with np.load(checkpoint) as data:
            m=int(data["m"])
            y,src,wt=[data[key] for key in ("y","src","wt")]
    else:m,y,src,wt=seed()
    assert m<=end and not end&1 and len(y)==len(src)==len(wt)
    start=monotonic()
    work=0
    print("start layer",m,"live",len(y),"mass",wt.sum(),"threads",threads,flush=True)
    while m<end and len(y):
        e=min([m+2*((m-T)//9),end]+[b for b in anchors if b>m])
        before=int(wt.sum())
        advance(f,m,e,y,pool,threads)
        work+=len(y)*((e-m)//2)
        y,src,wt=collect(y,src,wt)
        assert len(y)==len(src)==len(wt) and wt.sum()<=before and np.all(wt>0)
        m=e
        print("layer",e,"live",len(y),"mass",wt.sum(),"lost",before-int(wt.sum()),
              "work",work,"seconds",round(monotonic()-start,2),
              (2*y).tolist() if len(y)<=30 else "",flush=True)
        store(m,y,src,wt)
    print("complete",m,len(y),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--threads",type=int,default=5)
    p.add_argument("--test",action="store_true")
    p.add_argument("--resume",action="store_true")
    p.add_argument("--end",type=int,default=S37)
    args=p.parse_args()
    with compile_local("ordinary_jump38",("-march=native",)) as lib:
        f=engine(lib)
        with ThreadPoolExecutor(max_workers=args.threads) as pool:
            try:
                check(f,pool,args.threads)
                if not args.test:main(f,pool,args.threads,args.end,args.resume)
            except InterruptedError:print("stopped by flag",flush=True)
