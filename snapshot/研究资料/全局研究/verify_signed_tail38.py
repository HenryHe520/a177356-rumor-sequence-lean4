"""Independently verify all changes in the late ordinary image using signed coordinates."""
from classify_units38 import events,V1,V3
from transport_orientations38 import A,I,check,test,bridge,unpack,here,compile_local,ct,FLAG
from concurrent.futures import ThreadPoolExecutor,as_completed
from time import monotonic
import argparse,csv

def audit(f,threads):
    roots,cuts,died=events(V3)
    anchors=[m for m in sorted(cuts) if m>=V1]
    assert anchors[0]==V1 and anchors[-1]==V3
    spans=list(zip(anchors,anchors[1:]))
    start=monotonic()
    def verify(edge):
        t,u=edge
        expected=dict(zip(cuts[t],cuts[u]))
        assert all(expected[x]==y for x,y in zip(cuts[t],cuts[u]))
        assert expected.pop(0)==0
        rs=sorted(expected)
        assert 0<len(rs)<=7
        ws=[2*r-t-2 for r in rs]
        h=t;ev=[]
        while h<u:
            k=min(h+(1<<34),u)
            ws,ev=bridge(f,h,ws,k,events=ev)
            h=k
            if h!=u:print("progress",t,h,u,round(monotonic()-start,1),flush=True)
        rows=unpack(t,rs,u,ws,ev)
        table=[]
        for r,x,y,d,e in rows:
            assert x==expected[r]
            assert d==(u if x==0 else 0)
            table.append((t,u,r,x,d))
        hits=[(m,rs[j],(w+m+2)//2) for m,j,w in ev]
        print("verified",t,u,len(rs),"marks",hits,"seconds",round(monotonic()-start,1),flush=True)
        return table,hits
    all_rows=[];marks=[]
    with ThreadPoolExecutor(max_workers=threads) as pool:
        work=[pool.submit(verify,z) for z in sorted(spans,key=lambda p:p[0]-p[1])]
        for item in as_completed(work):
            rows,hits=item.result()
            all_rows.extend(rows);marks.extend(hits)
    with (here/"verified_signed38.tsv").open("w",encoding="ascii",newline="") as fp:
        w=csv.writer(fp,delimiter="\t",lineterminator="\n")
        w.writerow(("start","stop","value_start","value_stop","death"))
        w.writerows(sorted(all_rows))
    print("signed checked",len(spans),len(all_rows),sum((b-a) for a,b,*_ in all_rows))
    print("encounters",sorted(marks))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--threads",type=int,default=3)
    a=p.parse_args()
    with compile_local("signed_blocks37",("-march=native",)) as lib:
        f=lib.orient_blocks
        f.argtypes=[I,ct.POINTER(I),ct.POINTER(I),ct.POINTER(I)]
        f.restype=None
        check(f);test(f)
        try:audit(f,a.threads)
        except InterruptedError:print("stopped by flag",flush=True)
