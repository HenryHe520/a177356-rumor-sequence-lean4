"""Ordinary recurrence only. Check the 15 witnesses and more preceding unit starts."""
from ordinary_image38 import advance,check,engine,here,compile_local,np,ThreadPoolExecutor,PAUSE,T,S37,M
from pathlib import Path
from time import monotonic
import csv
import argparse

B=396567204446
d1,d2,d3=321524705024,345064814766,395822775832
known={1:d1,1<<22:d2,2:M,1<<14:d3}
targets={64:42796863072,4:58631505344,1<<12:86434497784,1<<33:102218138438,
         8:129910068882,15:131390083944,17:265177120504,1<<21:266657135566,
         5:310132706664,256:337935699104,1<<23:353770341376}
ckpt=here/"live_extra38.npz"


def entry(j):
    if j<=37:return 1<<j
    m=T-j+38
    v=20+j-38
    assert (1<<38)%m==v and 1<<37<m-1
    for i in range(m+1,T+1):v=2*v%i
    return v


def main(f,pool,threads,bound,resume):
    assert 37<=bound<=10000
    # Include all unit inputs from t=T through T-bound.
    js=list(range(bound+1))+[-5,-15,-17]
    roots=[entry(j) if j>=0 else -j for j in js]
    assert set(roots).issuperset(set(known)|set(targets))
    if resume:
        with np.load(ckpt) as saved:
            assert saved["js"].tolist()==js
            m=int(saved["m"])
            y=saved["y"]
    else:
        m=T+2
        y=np.array([((x*2%(T+1))*2%m)//2 for x in roots],dtype=np.int64)
    positions=sorted({S37,M,B,*known.values(),*(s-2 for s in known.values())})
    start=monotonic()
    print("ordinary extra",len(y),m,bound,flush=True)
    while m<B:
        e=min(m+(1<<33),*(c for c in positions if c>m))
        advance(f,m,e,y,pool,threads)
        m=e
        a={r:2*int(v) for r,v in zip(roots,y)}
        for z,hit in known.items():
            if m<hit:assert a[z]>0
            if m==hit-2:assert 2*(2*a[z]%(m+1))==m+2
            if m>=hit:assert a[z]==0
        tmp=ckpt.with_suffix(".tmp")
        with tmp.open("wb") as out:np.savez(out,m=m,js=js,y=y)
        tmp.replace(ckpt)
        if m in (S37,M,B):
            with (here/("ordinary_extra38_"+str(m)+".tsv")).open("w",encoding="ascii",newline="\n") as out:
                print("unit_start\tT_value\tlayer\tvalue",file=out)
                for j,x,v in zip(js,roots,y):print(T-j if j>=0 else "-",x,m,2*v,sep="\t",file=out)
        print(m,len(set(y)),round(monotonic()-start,2),flush=True)
    a={r:2*int(v) for r,v in zip(roots,y)}
    assert all(a[r]==v for r,v in targets.items())
    assert set(a.values())=={0,*targets.values()}
    for d in sorted(targets.values()):
        print("value",d,"unit offsets",[j for j,v in zip(js,2*y) if j>=0 and v==d],flush=True)
    print("witnesses verified",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--threads",type=int,default=4)
    parser.add_argument("--bound",type=int,default=124)
    parser.add_argument("--resume",action="store_true")
    args=parser.parse_args()
    with compile_local("ordinary_jump38",("-march=native",)) as lib:
        f=engine(lib)
        with ThreadPoolExecutor(max_workers=args.threads) as pool:
            try:
                check(f,pool,args.threads)
                main(f,pool,args.threads,args.bound,args.resume)
            except InterruptedError:print("stopped by flag",flush=True)
