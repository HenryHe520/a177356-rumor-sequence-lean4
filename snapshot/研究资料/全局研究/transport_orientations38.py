"""Transport both ordinary orientations using the independent signed C recurrence."""
import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from random import Random
from time import monotonic
import argparse
from route import here,compile_local
from replay_signs37 import I,A,check,FLAG

T=(1<<38)-20
S37=311022909472
M=353617531486
V1=608231808384
V2=619986226720
V3=969355365422
Z=2071605984630
H=8222637803616
J=9242825947646
anchors=(S37,M,V1,V2,V3,Z,H,J)


def marks(m,w):
    return int(w==0 or abs(w)==m-2)


def bridge(f,t,vs,b,block=1<<27,events=None):
    # Each interval [t,b) includes its left endpoint only. Locate all hits exactly.
    assert 0<t<=b<1<<55 and not (t|b|block)&1 and 1<=len(vs)<=12 and block>0
    n=len(vs)
    if events is None:
        events=[]
    def step(t,b,vs):
        if FLAG.exists():
            raise InterruptedError()
        times=A(*([t]*12))
        signs=A(*(vs+vs[-1:]*(12-n)))
        hits=A()
        f(b-t,times,signs,hits)
        out=list(signs[:n])
        assert all(m==b for m in times) and all(abs(w)<=b for w in out)
        if any(hits):
            if b==t+2:
                for j,w in enumerate(vs):
                    assert hits[j]==marks(t,w)
                    if hits[j]:
                        events.append((t,j,w))
            else:
                mid=t+2*((b-t)//4)
                before=len(events)
                tmp=step(t,mid,vs)
                again=step(mid,b,tmp)
                assert again==out
                assert sum(hits[:n])==len(events)-before
        return out
    while t<b:
        e=min(b,t+block)
        vs=step(t,e,vs)
        t=e
    return vs,events


def unpack(t,roots,t1,w1,events):
    # A root and its reflection may merge at a center, and 0 stays absorbing.
    a=[1]*len(roots)
    b=[-1 if r>1 else None for r in roots]
    deaths=[[0,0] for _ in roots]
    for m,j,w in events+[(t1,i,w) for i,w in enumerate(w1) if marks(t1,w)]:
        if w==0:
            if b[j]:
                b[j]=1
        elif m!=t:
            if w==m-2 and a[j]:
                deaths[j][0]=m
                a[j]=0
            if b[j] and b[j]*w==m-2:
                deaths[j][1]=m
                b[j]=0
    def get(e,w):
        if e is None:
            return None
        return (t1+2+e*w)//2 if e else 0
    return [(r,get(a[j],w1[j]),get(b[j],w1[j]),*deaths[j]) for j,r in enumerate(roots)]


def test(f):
    rnd=Random(38103)
    cells=0
    for t in (6,8,10,26,54,112,314,1<<39,T):
        for p in range(15):
            roots=[1,2,t,(t+2)//2]+[rnd.randrange(1,t+1) for _ in range(8)]
            t1=t+2*rnd.randint(1,103)
            signs=[2*x-t-2 for x in roots]
            out,ev=bridge(f,t,signs,t1,34)
            vals=unpack(t,roots,t1,out,ev)
            for j,(r,x,y,m,n) in enumerate(vals):
                z=r
                for s in range(t+1,t1+1):
                    z=(2*z-1)%s+1
                assert 2*z-t1-2==out[j]
                for v,b,d in ((r,x,m),(t+2-r,y,n)):
                    if v>t:
                        assert b is None
                        continue
                    hit=0
                    for s in range(t+1,t1+1):
                        v=2*v%s
                        if v==0 and not hit:
                            hit=s
                        cells+=1
                    assert (v,hit)==(b,d)
    print("orientation tests ordinary steps",cells,flush=True)


def work(f,t,roots,end,threads,name):
    assert t<end and not (t|end)&1
    started=monotonic()
    signs=[2*r-t-2 for r in roots]
    events=[]
    print("start",t,"end",end,"roots",roots,flush=True)
    stop=t
    def run(slice_start):
        return bridge(f,stop,signs[slice_start:slice_start+12],target)
    with ThreadPoolExecutor(max_workers=threads) as pool:
        while stop<end:
            target=min([end,stop+(1<<33)]+[x for x in anchors if x>stop])
            jobs=list(range(0,len(roots),12))
            answers=list(pool.map(run,jobs))
            signs=[]
            newly=[]
            for off,(out,ev) in zip(jobs,answers):
                signs.extend(out)
                newly.extend((m,off+j,w) for m,j,w in ev)
            events.extend(sorted(newly))
            for event in sorted(newly):
                print("encounter",*event,flush=True)
            rows=unpack(t,roots,target,signs,events)
            print("layer",target,"fold",len(set(map(abs,signs))),
                  "seconds",round(monotonic()-started,2),flush=True)
            path=here/(name+"_"+str(target)+".tsv")
            with path.open("w",encoding="ascii",newline="\n") as fp:
                print("start\troot\tlayer\tvalue\treflected_value\tfirst_zero\treflected_zero\tsigned",file=fp)
                for row,w in zip(rows,signs):
                    r,x,y,d,e=row
                    print(t,r,target,x,y,d,e,w,sep="\t",file=fp)
            if target in anchors or target==end:
                print("targets",sorted(set(v for r,x,y,d,e in rows for v in (x,y) if v is not None)),flush=True)
                print("ordinary",[(r,x,d) for r,x,y,d,e in rows],flush=True)
            stop=target
    return rows


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--end",type=int,default=M)
    parser.add_argument("--threads",type=int,default=4)
    parser.add_argument("--file")
    parser.add_argument("--name",default="unit38")
    parser.add_argument("--test",action="store_true")
    args=parser.parse_args()
    if not args.file:
        t=T
        roots=[1<<j for j in range(38)]+[3,5,7,9,11,13,15,17,19,21]
    else:
        from check_lifted_layer import load_list
        n,c,a=load_list(here/args.file,T)
        t=2*n
        roots=[2*x for x in a]
        assert len(set(roots))==c and all(2<=x<=(t+2)//2 for x in roots)
    with compile_local("signed_blocks37",("-march=native",)) as lib:
        f=lib.orient_blocks
        f.argtypes=[I,ct.POINTER(I),ct.POINTER(I),ct.POINTER(I)]
        f.restype=None
        check(f)
        try:
            test(f)
            if not args.test:
                work(f,t,roots,args.end,args.threads,args.name)
        except InterruptedError:
            print("stopped by flag",flush=True)
