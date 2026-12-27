"""Check the first center past M with the absolute-value recurrence."""
from route import here,compile_local
from check_fold_candidates import T
from check_fold_orientations import START
from canonical_after_M import M
from time import monotonic
import ctypes as ct
import argparse
from random import Random

S=311022909472
pause=here/'pause_replay.flag'
I=ct.c_int64
file=here/'absolute_center37.tsv'
def check(f):
    rnd=Random(137437)
    for i in range(1000):
        t=rnd.choice((2,15,17,8362,T,M,1<<45))
        y=rnd.randrange(0,t+2)
        v=I(y)
        a=f(t,t+789,ct.byref(v))
        for m in range(t+1,t+790):
            y=abs(2*y-m)
            if y==0 or y==m-2:break
        assert m==a and y==v.value
    print('tests',1000,flush=True)
def run(f,end):
    assert M<end<1<<52
    t,y=T,T+2-16
    if file.exists():
        for line in file.read_text(encoding='ascii').splitlines():
            m,w=map(int,line.split())
            assert m>t and 0<=w<=m+1
            t,y=m,w
            if not y and t>M:
                print('already hit',t,flush=True)
                return
    v=I(y)
    t0=monotonic()
    print('start',t,y,flush=True)
    with file.open('a',encoding='ascii',newline='\n') as out:
        last=t
        while t<end:
            stop=min(c for c in [START,S,M,end,t+(1<<32)] if c>t)
            while t<stop:
                if pause.exists():print('stopped by flag',t,flush=True);return
                t=f(t,min(stop,t+(1<<27)),ct.byref(v))
                y=v.value
                hit=y in (0,t-2)
                if hit or t==stop:print(t,y,sep='\t',file=out,flush=True)
                if hit or t in (START,S,M,end) or t-last>=1<<35:
                    print('mark' if hit else 'value',t,y,'seconds',round(monotonic()-t0,2),flush=True)
                    last=t
                if t==START:assert y==2*172047277304-START-2
                if t==S:assert y==S+2-2*82969793960
                if t==M:assert y==M-2
                if t>M and not y:
                    print('first center past M',t,flush=True)
                    return
    print('incomplete',t,y,flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--stop',type=int,default=1<<44)
    with compile_local('absolute_center37',('-march=native',)) as lib:
        f=lib.absolute_checkpoint
        f.restype=I
        f.argtypes=[I,I,ct.POINTER(I)]
        check(f)
        run(f,parser.parse_args().stop)
