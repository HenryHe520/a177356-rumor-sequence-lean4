"""Check all descending interior pairs, retaining counts of both exit types."""
import argparse
import ctypes as ct
from time import monotonic
from pathlib import Path
from route import compile_local,here
V=ct.c_void_p
U=ct.c_uint32
L=ct.c_uint64

def configure(lib):
    lib.drop.argtypes=[U,U,V]
    lib.drop.restype=U
    lib.down.argtypes=[U,U,V,V,V,V,U]
    lib.down.restype=ct.c_int

def run(lib,h,test=False):
    assert 5<=h<(1<<31)
    n=(h-3)//2
    a=(L*n)();b=(L*n)()
    stats=(L*11)()
    stats[0]=lib.drop(h,0,a)
    assert stats[0]==n
    tr=(U*(h*2 if test else 196609))()
    s=h;step=4
    while stats[0] and s>4:
        lo=max(s-step,4)
        assert lib.down(s,lo,a,b,stats,tr,h if test else 0xffffffff)==1
        if (s-stats[8])&1:a,b=b,a
        s=stats[8]; step*=2
        if (here/"pause_replay.flag").exists():raise InterruptedError()
    assert stats[0]==0 and stats[1]+stats[2]==n,tuple(stats)
    if test:verify(h,stats,tr)
    if not test:
        marks={h-1:1} if not h%2 else {}
        for k in range(tr[0]):
            s,w,z=tr[1+3*k:4+3*k]
            offset=s if w==1 else s-1
            assert offset not in marks
            marks[offset]=z*w
        marks[2]=stats[1]+1
        marks[1]=marks[0]=2*marks[2]
        assert sum(marks[i] for i in marks if i>=2)==h-2
        with (here/f'down_offsets_{h}.tsv').open('w',encoding='ascii',newline='\n') as f:
            print("offset","target","count",sep="\t",file=f)
            for i in sorted(marks):
                print(i,i%2,marks[i],sep="\t",file=f)
    return [h,stats[1]+1,2*stats[2]+(h%2==0),*stats[3:]]

def verify(h,stat,tr):
    expect=[0]*(h*2)
    for r in range(1,(h-3)//2+1):
        z=r;y=h-2-r
        for m in range(h-1,3,-1):
            z=2*z%m;y=2*y%m
            assert z+y==m-2
            if not z*y or z==y:
                expect[m*2+int(z==y)]+=1
                break
        else:raise AssertionError((h,r))
    assert expect==list(tr)
    C=0
    for r in range(1,h-1):
        for m in range(h-1,1,-1):
            r=2*r%m
            if r==0:break
        C+=int(m==2)
    assert C==stat[1]+1

def main(lib):
    arg=argparse.ArgumentParser()
    arg.add_argument("--start",type=int,default=8)
    arg.add_argument("--stop",type=int,default=23)
    arg.add_argument("--test",type=int,default=240)
    a=arg.parse_args()
    ts=monotonic()
    for h in range(5,a.test+1):run(lib,h,True)
    print("direct checks",5,a.test,round(monotonic()-ts,3),flush=True)
    print("H C_H H-1-2C minEdge minCentre #Edge #Centre work exit minEdgePred minCentrePred sec",flush=True)
    for k in range(a.start,a.stop+1):
        h=1<<k
        v=run(lib,h)
        print(*v,round(monotonic()-ts,2),flush=True)
    print("OK")
if __name__=="__main__":
    with compile_local("down_pairs",("-march=native",)) as lib:
        configure(lib)
        try:main(lib)
        except InterruptedError:print("stopped by flag")
