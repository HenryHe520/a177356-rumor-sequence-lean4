"""Independent verification of marked layers by the ordinary descending map."""
import ctypes as ct
import argparse
from time import monotonic
from route import compile_local,here
V=ct.c_void_p
U=ct.c_uint32
B=ct.c_uint64

def configure(lib):
    lib.targets.argtypes=[U,U,V,V]
    lib.initall.argtypes=[U,U,V,V]
    lib.initall.restype=B
    lib.advance.argtypes=[U,U,V,V,V,V]

def run(lib,h,d):
    assert 5<=h<1<<31 and 1<=d<=min(h-4,25)
    rows=(U*131073)()
    tab=(U*(1<<d))()
    assert lib.targets(h,d,tab,rows)==1
    word=lib.initall(h,d,tab,None)
    cap=word%2**32
    a=(B*cap)();b=(B*cap)()
    assert lib.initall(h,d,tab,a)==word
    s=h-d;step=32
    stats=(B*4)(cap,s,0,0)
    if h>10000:print("table",h,d,cap,word>>32,flush=True)
    while stats[0] and s>4:
        lo=max(s-step,4)
        assert lib.advance(s,lo,a,b,stats,rows)==1
        if (s-stats[1])&1:a,b=b,a
        s=stats[1];step=min(2*step,1<<24)
        if (here/"pause_replay.flag").exists():raise InterruptedError()
    assert stats[0]==0 and stats[2]==word>>32
    marks={rows[j*2+1]:rows[j*2+2] for j in range(rows[0])}
    assert len(marks)==rows[0]
    marks[2]=1+sum(c for i,c in marks.items() if i%2==0)
    marks[0]=marks[1]=2*marks[2]
    assert sum(marks[i] for i in marks if i>=2)==h-2
    return marks,stats[3]

def main(lib):
    arg=argparse.ArgumentParser()
    arg.add_argument("powers",nargs="*",type=int,default=[27,28])
    arg.add_argument("--d",type=int,default=22)
    opt=arg.parse_args()
    ts=monotonic()
    for h in range(5,244):
        for d in [1,min(h-4,4),min(h-4,9)]:
            counts,work=run(lib,h,d)
            for i in range(max(0,h-10),h):
                exact=0
                for x in range(1,1<<(h-i),2):
                    if sum((j+i)*(x&(1<<j)) for j in range(h-i))%(1<<(h-i))==i%2:exact+=1
                assert counts.get(i,0)==exact,(h,d,i,counts,exact)
    print("small cases passed",round(monotonic()-ts,3),flush=True)
    for k in opt.powers:
        h=1<<k
        ref={}
        for r in (here/f'down_offsets_{h}.tsv').read_text().splitlines()[1:]:
            i,par,c=map(int,r.split())
            assert i%2==par and i not in ref
            ref[i]=c
        marks,work=run(lib,h,min(h-4,opt.d))
        assert marks==ref
        print("all offsets match",h,len(marks),work,round(monotonic()-ts,3),flush=True)

if __name__=="__main__":
    with compile_local("unfold_desc",("-march=native",)) as lib:
        configure(lib)
        try:main(lib)
        except InterruptedError:print("stopped by flag")
