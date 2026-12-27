"""Positive digit expansions of 1 up to the synchronized layer S.
Continue from the independent absolute replay exactly at S."""
from route import here,compile_local
from absolute_center37 import S,check,I,pause
from time import monotonic
import ctypes as ct
file=here/'one_to_sync.tsv'
def run(f):
    t,y=0,0
    if file.exists():
        for line in file.read_text(encoding='ascii').splitlines():
            u,v=map(int,line.split())
            assert t<u<=S and 0<=v<=u
            t,y=u,v
    v=I(y)
    t0=monotonic()
    print('start',t,y,flush=True)
    with file.open('a',encoding='ascii',newline='\n') as out:
        last=t
        while t<S:
            stop=min((t//(1<<32)+1)<<32,S)
            while t<stop:
                if pause.exists():
                    print('paused',t,flush=True)
                    return
                t=f(t,min(stop,t+(1<<27)),ct.byref(v))
                y=v.value
                hit=y in (0,t-2)
                if hit or t==stop:print(t,y,sep='\t',file=out,flush=True)
                if hit or t==S or t-last>=1<<35:
                    print('center' if not y else ('mark' if hit else 'cut'),t,y,'seconds',round(monotonic()-t0,2),flush=True)
                    last=t
    assert t==S and y==S+2-2*82969793960
    print('agrees at synchronization',S,y,flush=True)
if __name__=='__main__':
    with compile_local('absolute_center37',('-march=native',)) as lib:
        f=lib.absolute_checkpoint
        f.restype=I
        f.argtypes=[I,I,ct.POINTER(I)]
        check(f)
        run(f)
