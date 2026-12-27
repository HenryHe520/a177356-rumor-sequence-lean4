"""Candidate unit-start witnesses, with absorbing zeros; first link to the center."""
from route import here,compile_local,U
import ctypes as ct
from time import monotonic
from random import Random
from check_fold_orientations import START,from_record
from check_extended_layer import PAUSE
T=(1<<37)-20

def check(lib):
    R=Random(386)
    for n in [2,6,34,1000,1<<32,1<<35,1<<37,T,START]:
        for j in range(30):
            target=n+2*R.randrange(600)
            A=[R.randrange(n+1) for _ in range(16)]
            a=(U*16)(*A)
            for i in range(n+1,target+1):
                A=[2*x%i for x in A]
            lib.ordinary16(n,target,a)
            assert list(a)==A
    print('checked',9*30*16,flush=True)

def search(lib,V):
    assert len(V)==16 and all(0<=x<=T for x in V)
    m=T
    a=(U*16)(*V)
    clock=monotonic()
    print('initial',m,V,flush=True)
    prev=m
    while m<START:
        if PAUSE.exists():print('stopped by flag',flush=True);return
        cut=min(START,m+(1<<26))
        lib.ordinary16(m,cut,a)
        m=cut
        if m==START or m-prev>=1<<34:
            print('checkpoint',m,list(a),round(monotonic()-clock,2),flush=True)
            prev=m
    targets=from_record()
    print('lanes',[-1 if not x else targets.index(x) for x in a],flush=True)

if __name__=='__main__':
    with compile_local('fold_candidates',('-march=native',)) as lib:
        lib.ordinary16.argtypes=(U,U,ct.c_void_p)
        lib.ordinary16.restype=None
        check(lib)
        search(lib,[1<<i for i in range(16)])
