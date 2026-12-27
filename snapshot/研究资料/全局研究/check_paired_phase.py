import ctypes as C
from fractions import Fraction as F
from pathlib import Path
from route import compile_local
import argparse

def test(lib,h,runs,betas,all_shifts=True):
    U,L,S=C.c_uint,C.c_ulonglong,C.c_ushort
    n=1<<h
    B=U*n
    cost=(S*(n*n))()
    low=B()
    lib.phase_cost(h,cost,B(),B(),low)
    top=max(cost)
    print("h",h,"total",sum(low),"max excess",top,"runs",runs,flush=True)
    v=(L*n)()
    w=(L*n)()
    u=(U*n)()
    z=(U*n)()
    bound=(L*3)()
    temp=(U*1)()
    phases=list(range(1,n)) if all_shifts else [1<<j for j in range(h)]
    data={}
    weights=[]
    for p,q in betas:
        assert p>0 and q>0
        def lift(k):
            low,hi=0,1<<48
            goal=1 << max(0,48*q-p*k)
            while low+1<hi:
                m=(low+hi)//2
                if m**q >= goal:
                    hi=m
                else:
                    low=m
            return hi
        weights.append((L*(2*top+1))(*(lift(i) for i in range(2*top+1))))
    for d in phases:
        if Path("pause_replay.flag").exists():
            print("paused")
            return
        lib.tropical(h,d,runs,cost,temp,u,z)
        row=[temp[0]]
        for b in weights:
            lib.paired(h,d,runs,cost,b,bound,v,w)
            assert bound[0]==0
            R=bound[1]-(1<<50)
            Z=bound[2]
            row.extend((R,Z,R-48+(Z-1).bit_length()))
        data[d]=row
    stem=f"phase_{h}_{runs}"
    if len(betas)==1:
        stem+=f"_b{betas[0][0]}_{betas[0][1]}"
    elif (1,3) in betas:
        stem+="_fine"
    if not all_shifts:
        stem+="_selected"
    with open(stem+".tsv","w",encoding="ascii") as fp:
        head=["d","minimum"]
        for p,q in betas:
            head.extend(f"{k}_{p}_{q}" for k in ("shift","maximum","ceil"))
        print(*head,sep="\t",file=fp)
        for d,row in data.items():
            print(d,*row,sep="\t",file=fp)
    for j in range(-1,h):
        ds=[d for d in phases if j<0 or d%(2<<j)==(1<<j)]
        print("v2",j,"phases",len(ds),"minimum",min(data[d][0] for d in ds),"zero",sum(data[d][0]==0 for d in ds))
        for i,(p,q) in enumerate(betas):
            ceil,d=max((data[d][3+3*i],d) for d in ds)
            print("beta",p,q,"exp",ceil,"d",d,"rate",round(ceil/(n*runs),6),"gain",round(float((F(1,2)-F(ceil,n*runs))*q/p),7))
    print("done",stem,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("h",type=int)
    p.add_argument("runs",type=int)
    p.add_argument("--select",action="store_true")
    p.add_argument("--minimum-only",action="store_true")
    p.add_argument("--fine",action="store_true")
    p.add_argument("--beta",type=int,nargs=2)
    a=p.parse_args()
    assert 3<=a.h<=13 and 1<=a.runs<=16
    with compile_local("paired_phase",("-march=native",)) as lib:
        test(lib,a.h,a.runs,[tuple(a.beta)] if a.beta else [] if a.minimum_only else ([(1,3),(2,5),(1,2),(3,5),(3,4)] if a.fine else [(1,1),(2,1),(4,1)]),not a.select)
