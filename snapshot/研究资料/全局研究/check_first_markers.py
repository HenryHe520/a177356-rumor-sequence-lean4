"""Recover every ordinary survivor at a sparse folded checkpoint, including orientations.
Labels refer to the last layer before a first boundary visit.
"""
import argparse
from collections import Counter,defaultdict
from pathlib import Path
from time import monotonic
from random import Random
import numpy as np
from check_reverse_witness import T,U,Id,PAUSE,compile_local,pred,configure,run,load_list

MASK=(1<<44)-1

def emit(x,y):
    # Label l=x. At even x the value is the center. At odd x it is the
    # smaller of the two predecessors mapping to 0 and 2, respectively.
    p=[(x+2)//2]
    for i in range(x,y,-1):
        p=[(r+b*i)//2 for r in p for b in (0,1)
           if not (r+b*i)%2 and 3<=(r+b*i)//2<i-1]
    return p

def incoming(lib,t,R,h=12,cap=1_500_000):
    assert 4<=t<R<(1<<44) and not (R%2 or t%2) and R-t<1<<20 and t>=3<<h
    a=(U*cap)();b=(U*cap)()
    head=(Id*(1<<h))();table=(Id*(6<<h))()
    m=R;c=work=peak=0
    while m>t:
        if PAUSE.exists():raise InterruptedError()
        k=min(m-t,h)
        d=pred(lib,m,k,a,c,b,cap,table,head)
        work+=c
        if d>cap:raise MemoryError(m,d)
        for x in range(m-k,m):
            for p in emit(x,m-k):
                if d==cap:raise MemoryError(m,d)
                b[d]=((x-t)<<44)|p
                d+=1
        peak=max(peak,d)
        a,b=b,a
        c=d;m-=k
    freq=Counter();sample={}
    roots={}
    for v in a[:c]:
        x=t+(v>>44);r=v&MASK
        assert t<=x<R and 3<=r<t and r not in roots
        roots[r]=x
        if x%2:
            assert t+2-r not in roots
            roots[t+2-r]=x
        freq[x]+=1;sample.setdefault(x,r)
    assert sum(count*(1+x%2) for x,count in freq.items())==len(roots)
    return freq,sample,roots,work,peak

def post(m,r,R):
    v=r;death=0
    for i in range(m+1,R+1):
        v*=2
        if v>i:v-=i
        elif v==i and not death:death=i
    assert 0<v<=R+1
    return min(v,R+2-v),death,v

def classify(t,R,freq):
    affected=defaultdict(Counter)
    killed=Counter()
    def add(m,r,count):
        d,death,v=post(m,r,R)
        values=affected[d]
        if death:killed[death]+=count
        else:values[v]+=count
        return d,death,v
    for r in (1,2,t):add(t,r,1)
    lines=[]
    for x,c in sorted(freq.items()):
        if PAUSE.exists():raise InterruptedError()
        m=x+2-x%2
        if x%2:killed[m]+=c
        d,death,v=add(m,2,c)
        lines.append((x,'E' if x%2 else 'C',c,d,death or '-',v if not death else '-'))
    return affected,killed,lines

def audit(lib):
    tests=starts=0
    for h in range(1,9):
        for offset in (0,2,18):
            t=max(12,3<<h)+offset
            for l in (2,6,14,32,54,88,114,202):
                R=t+l
                counts,sample,roots,work,peak=incoming(lib,t,R,h=h,cap=3*t)
                affect,killed,lines=classify(t,R,counts)
                answer=defaultdict(Counter);zeros=Counter()
                for r in range(1,t+1):
                    d=fold=min(r,t+2-r)
                    first=None
                    for i in range(t+1,R+1):
                        d=min(2*d,i+2-2*d)
                        if d<=2 and first is None:first=i-1
                    if fold>=3:
                        assert first==roots.get(r)
                    v=r;death=0
                    for i in range(t+1,R+1):
                        v=2*v%i
                        if not v:
                            death=i
                            break
                    if first is not None or fold<3:
                        vals=answer[d]
                        if death:zeros[death]+=1
                        else:vals[v]+=1
                    elif death:raise AssertionError
                    starts+=1
                assert dict(affect)==dict(answer) and killed==zeros
                tests+=1
    print("exact exhaustive comparisons",tests,"starting values",starts,flush=True)

def main(lib,file,save):
    start=monotonic()
    n,c,X=load_list(file,T);R=2*n
    a=np.ctypeslib.as_array(X)
    assert len(a)==c and min(a)>0 and max(a)*4<R+2
    print("T R folded",T,R,c,flush=True)
    freq,sample,roots,work,peak=incoming(lib,T,R)
    print("labels",len(freq),"interior roots",len(roots),"expanded",work,
          "peak",peak,"seconds",round(monotonic()-start,2),flush=True)
    affected,killed,lines=classify(T,R,freq)
    print("affected",len(affected),"deaths",sum(killed.values()),"layers",len(killed),flush=True)
    print("first hits",sorted(killed.items())[:40],flush=True)
    print("labels, type, count per lane, end fold, later death, end v, example",flush=True)
    for row in lines[:32]:print(*row,sample[row[0]],flush=True)
    if save:
        out=Path("lift38_labels.tsv")
        with out.open('w',encoding='ascii',newline='\n') as f:
            print("s","type","count","fold","later_death","final","sample",sep='\t',file=f)
            for row in lines:print(*row,sample[row[0]],sep='\t',file=f)
        with Path("lift38_deaths.tsv").open('w',encoding='ascii',newline='\n') as f:
            print("m","count",sep='\t',file=f)
            for row in sorted(killed.items()):print(*row,sep='\t',file=f)
    assert all(not d%2 for d in affected)
    where=np.nonzero(np.isin(a,np.array([d//2 for d in affected],dtype=np.uint64)))[0]
    assert len(where)==len(affected) and {int(a[i])*2 for i in where}==set(affected)
    print("all affected values in snapshot",len(where),flush=True)

    if not save:return
    missing=[]
    with Path("lift38_directions.tsv").open('w',encoding='ascii',newline='\n') as f:
        print("index","distance","clean_each","low","high",sep="\t",file=f)
        for index in where:
            if PAUSE.exists():raise InterruptedError()
            d=2*int(a[index]);v=R+2-d
            counter=affected[d]
            assert set(counter)<={d,v}
            if d==2:clean=0
            else:
                _,clean=run(lib,T,R,d,h=12,cap=1_500_000)
            if not clean+counter[d]:missing.append(d)
            if not clean+counter[v]:missing.append(v)
            print(index,d,clean,counter[d],counter[v],sep='\t',file=f,flush=True)
    print("missing",sorted(missing)[:50],"count",len(missing),"positive final",
          2*c-len(missing),"seconds",round(monotonic()-start,3),flush=True)
    print("OK",flush=True)

if __name__=="__main__":
    q=argparse.ArgumentParser()
    q.add_argument("--snapshot",type=Path)
    q.add_argument("--save",action="store_true")
    args=q.parse_args()
    with compile_local("reverse_witness",("-march=native",)) as lib:
        configure(lib)
        try:
            if args.snapshot:main(lib,args.snapshot,args.save)
            else:audit(lib)
        except InterruptedError:print("stopped by flag",flush=True)
