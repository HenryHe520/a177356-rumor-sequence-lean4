from pathlib import Path
import ctypes as C,os,tempfile,subprocess,_ctypes
from collections import Counter
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan/toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
U=C.c_uint32
W=C.c_uint64
def sweep(lib,n,stop,mode):
    out=(W*10)()
    lib.sweep.argtypes=[U,U,U,C.POINTER(U),C.POINTER(U),C.POINTER(W)]
    lib.sweep.restype=U
    expected=2*(n-3) if mode else 2048*n-12
    status=lib.sweep(n,stop,mode,(U*(stop+1))(),(U*(2*expected))(),out)
    assert not status and out[0]+out[2]+out[9]==expected
    print('exceptional' if mode else 'full',n,'count',expected,'direct deaths and last',*out[:2],
          'joins and last',*out[2:4],'remaining groups at M / 2M / 5061760 (zero also if stopped)',*out[4:7],
          'finished at',out[7],'open groups and mass',*out[8:],flush=True)
    return list(out)
def run(lib):
    lib.replay.argtypes=[U,U,U,U];lib.replay.restype=U
    assert lib.replay(735977,5061760,1449322158,968101906)==0
    print('independent replay from 735977 to first death 1449322158 PASS',flush=True)
    for mode in (0,1):
        out=sweep(lib,512,1<<24,mode)
        assert not out[8]
    print('PASS')
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=here) as d:
        dll=Path(d)/'cohort.dll'
        subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'cohort.c'],cwd=here,check=True)
        lib=C.CDLL(str(dll))
        try:run(lib)
        finally:_ctypes.FreeLibrary(lib._handle)
