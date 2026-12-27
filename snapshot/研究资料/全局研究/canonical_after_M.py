"""Continue from the recorded absorption at M with residue 2 until the next true zero."""
from route import here,compile_local,configure,trace
from resume_route import records
from time import monotonic
import argparse

M=353617531486
PAUSE=here/'pause_replay.flag'

def replay(stop):
    assert M<stop<1<<55 and not stop%2
    path=here/'canonical_after_M.tsv'
    assert list(records(here/'canonical_continuation.tsv'))[-1]==(M,'Z',2)
    s,r=M,2
    if path.exists():
        for m,k,x in records(path):
            assert s<m and 0<x<m and not (m%2 or x%2)
            assert k in '-UVZ' and (k=='-')==(x!=2)
            s,r=m,x
            if k=='Z':
                print('already ended',m,flush=True)
                return
    print('start',s,r,flush=True)
    clock=monotonic()
    with compile_local('route',('-march=native',)) as lib, path.open('a',encoding='ascii',newline='\n') as file:
        configure(lib)
        prev=s
        while s<stop:
            end=min(stop,s+(1<<31))
            while s<end:
                if PAUSE.exists():
                    print('stopped by flag',s,flush=True)
                    return
                nextcut=min(end,s+(1<<27))
                for m,k,x in trace(lib,s,nextcut,r//2):
                    if k!='-' or m==end:
                        print(m,k,x,sep='\t',file=file,flush=True)
                    if k!='-' or m-prev>=1<<34 or m==stop:
                        print('state',m,k,x,'seconds',round(monotonic()-clock,2),flush=True)
                        prev=m
                    if k=='Z':
                        print('first true zero',m,flush=True)
                        return
                    s,r=m,x
            assert s==end
    print('incomplete',s,r,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--stop',type=int,default=1<<44)
    replay(p.parse_args().stop)
