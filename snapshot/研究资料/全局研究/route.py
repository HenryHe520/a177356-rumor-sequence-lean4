"""Replay a single folded path with oriented boundary labels."""
import ctypes as ct
import os
from pathlib import Path
import subprocess
import tempfile
import sys
from contextlib import contextmanager
from _ctypes import FreeLibrary

here = Path(__file__).resolve().parent
cc = Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/leanc.exe'
U = ct.c_uint64

@contextmanager
def compile_local(name,flags=()):
    with tempfile.TemporaryDirectory(dir=here) as tmp:
        dll = Path(tmp)/(name+'.dll')
        subprocess.run([os.environ.get('LEANC',str(cc)), '-O3',*flags,'-shared','-o',str(dll), name+'.c'],cwd=here,check=True)
        lib = ct.CDLL(str(dll))
        try:
            yield lib
        finally:
            FreeLibrary(lib._handle)

def configure(lib):
    for f in [lib.next_event,lib.tent_event]:
        f.argtypes = [U,U,U,ct.POINTER(U)]
        f.restype = U

def trace(lib,start,last,y=1):
    assert 4<=start<=last<2**61 and start%2==last%2==0 and 1<=y<start//2
    n,end = start//2,last//2
    b=(U*2)()
    while n<end:
        m=lib.next_event(n,y,end,b)
        assert n<m<=end
        y,label=b
        yield 2*m,'-UVZ'[label],2*y
        n=m

def check(lib,start,last):
    b=(U*2)()
    m=start
    for k,label,r in trace(lib,start,last):
        e=lib.tent_event(m,2,last,b)
        assert e==k and b[0]=={'U':1,'V':2,'Z':2,'-':0}[label],(m,k,e,label,b[0])
        yield k,label,r
        m=k

if __name__=='__main__':
    first=int(sys.argv[1]) if len(sys.argv)>1 else 4
    bound=int(sys.argv[2]) if len(sys.argv)>2 else 2**24
    with compile_local('route') as lib:
        configure(lib)
        run=check if '--tent' in sys.argv else trace
        print('from',first,'to',bound,'method',run.__name__,flush=True)
        for k,e,r in run(lib,first,bound):
            print(k,e,r,flush=True)
