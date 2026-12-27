"""All changes of the positive image from M on the exact 16-element set."""
import argparse
import json
from time import monotonic
from ordinary_image38 import (here, compile_local, engine, np, PAUSE, T, M, V1, V2, V3, Z,check,
                              ThreadPoolExecutor)
from weight_image38 import profile, table, B, d3, units
ck=here/"image_events38.json"


def count(y):
    return len(set(y)-{0})


def whole(y):
    return (y*2).tolist()


def main(f,end,resume):
    started=monotonic()
    a,b,h,losses=profile()
    roots=sorted(b)
    assert len(roots)==16 and all(0<i<M and not i%2 for i in roots)
    unitsM=units(M)
    ids={i:j for j,i in enumerate(roots)}
    def covered(y,k,l):
        return count(y)==len({y[ids[x]] for j,(r,x) in unitsM.items() if k<=j<=l and x}-{0})
    def report(m,y):
        return [covered(y,k,l) for k,l in [(0,124),(0,70),(14,70),(23,70)]]
    if resume:
        data=json.loads(ck.read_text(encoding="ascii"))
        assert data["roots"]==roots
        m=data["layer"]
        y=np.array(data["values"],dtype=np.int64)//2
    else:
        m=M
        data=dict(roots=roots,changes=[],anchors={})
        y=np.array(roots,dtype=np.int64)//2
    assert m<=end and m%2==end%2==0 and end<=Z
    print("start",m,"end",end,"alive",count(y),"covered",report(m,y),flush=True)
    def one(m,y,e):
        z=y.copy()
        if PAUSE.exists():raise InterruptedError()
        f(m//2,len(z),(e-m)//2,z.ctypes.data)
        assert np.min(z)>=0 and 2*np.max(z)<e
        return z
    def step(m,y,e):
        z=one(m,y,e)
        if count(z)<count(y):
            if e==m+2:
                assert [2*(2*x%(m+1))%e for x in whole(y)]==whole(z)
                zero=[r for r,w,u in zip(roots,y,z) if w and not u]
                same=sorted({int(2*v) for i,v in enumerate(z) if v and any(y[j]!=y[i] and z[j]==v for j in range(i))})
                assert same or zero
                row=dict(layer=e,before=whole(y),values=whole(z),zero=zero,merged=same)
                data["changes"].append(row)
                print("change",e,"alive",count(z),"zero",zero,"merged",same,"covered",report(e,z),flush=True)
            else:
                mid=m+2*((e-m)//4)
                u=step(m,y,mid)
                assert np.array_equal(z,step(mid,u,e))
        else:assert count(z)==count(y)
        return z
    anchors=(d3,B,429207571064,490939436720,577364048638,V1,V2,V3,Z)
    while m<end and count(y):
        limit=min([end,m+(1<<33)]+[x for x in anchors if x>m])
        while m<limit:
            e=min(limit,m+(1<<26))
            y=step(m,y,e)
            m=e
        if m in anchors:
            data["anchors"][str(m)]=whole(y)
            path=here/f"fromM38_{m}.tsv"
            if path.exists():
                ref=table("fromM38",m,M)
                assert whole(y)==[ref[x][0] for x in roots]
            if m==B:assert set(whole(y))=={0,*h}
        data["layer"]=m
        data["values"]=whole(y)
        tmp=ck.with_suffix(".tmp")
        tmp.write_text(json.dumps(data,indent=1),encoding="ascii")
        tmp.replace(ck)
        print("layer",m,"alive",count(y),"seconds",round(monotonic()-started,2),flush=True)
    print("done",m,sorted(set(whole(y))),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--end",type=int,default=V3)
    args=parser.parse_args()
    with compile_local("ordinary_jump38",("-march=native",)) as lib:
        f=engine(lib)
        try:
            with ThreadPoolExecutor(max_workers=1) as pool:check(f,pool,1)
            main(f,args.end,args.resume)
        except InterruptedError:print("stopped by flag",flush=True)
