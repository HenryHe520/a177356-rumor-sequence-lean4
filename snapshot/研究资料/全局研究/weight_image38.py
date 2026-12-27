"""Push the complete ordinary mass at R through S, M, B and later checkpoints."""
from check_late_roots38 import (here, csv, defaultdict, table, reaching, deaths, T, S, M,
                                B, d1, d2, d3, Z, V1, folds, targets, known)
from ordinary_image38 import R, SIZE
from collections import Counter


def ingest():
    start={}
    with (here/f"live38_{S}.tsv").open(encoding="ascii") as fp:
        for row in csv.DictReader(fp,delimiter="\t"):
            m,y,t,x,c=map(int,row.values())
            assert m==S and t==R and 0<x<R and 0<y<S and c>0
            assert y not in start
            start[y]=(x,c)
    assert set(start)<=folds("S",S)
    return start


def push(live,branch):
    future={}
    lost=Counter()
    for y,(x,c) in live.items():
        z,e=branch[y]
        if z:
            w,t=future.get(z,(x,0))
            future[z]=(min(w,x),c+t)
        else:lost[e]+=c
    assert sum(lost.values())+mass(future)==mass(live)
    return future,lost


def mass(live):
    return sum(c for x,c in live.values())


def profile():
    a=ingest()
    sm=table("fromS38",M,S)
    mb=table("fromM38",B,M)
    b,c=push(a,sm)
    e,f=push(b,mb)
    assert set(e)==set(targets.values())
    assert set(c)|set(f)=={d1,d2,M,d3}
    assert reaching(table("unit38",S,T))<=set(a)
    assert reaching(table("unit38",M,T))<=set(b)
    for i,l,U in [(S,a,set(sm)),(M,b,reaching(sm)),(B,e,reaching(mb))]:
        print("layer",i,"alive",len(l),"seeds",mass(l),"absent from upper",sorted(U-set(l)))
    print("losses",dict(sorted((c+f).items())))
    print("B states",sorted((y,n) for y,(x,n) in e.items()))
    return a,b,e,c+f

def units(i):
    out={}
    with (here/f"ordinary_extra38_{i}.tsv").open(encoding="ascii") as fp:
        for row in csv.DictReader(fp,delimiter="\t"):
            t,x,s,y=row.values()
            assert int(s)==i
            j=T-int(t) if t!="-" else -int(x)
            out[j]=(int(x),int(y))
    return out


def witnesses():
    a,b,e,ls=profile()
    assert folds("S",S)-set(a)=={12391894888}
    assert folds("M",M)-set(b)=={M,260389729486}
    assert len(a)==35 and len(b)==16 and len(e)==11
    assert [mass(z) for z in (a,b,e)]==[12040546,8268304,7926959]
    with (here/"weight38.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("layer\tvalue\tseed_layer\tseed_value\tcount_at_R",file=fp)
        for i,l in [(S,a),(M,b),(B,e)]:
            for y,(x,c) in sorted(l.items()):print(i,y,R,x,c,sep="\t",file=fp)
    return a,b,e


if __name__=="__main__":
    witnesses()
