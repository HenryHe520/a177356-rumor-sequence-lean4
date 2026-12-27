"""First-contact engine from R32, shared by both R35 scans."""
import ctypes as C, os, subprocess, tempfile, sys
from pathlib import Path
from collections import Counter, defaultdict
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'

I=C.c_uint
def contacts(n):
    assert 256<=n<=16777216
    with tempfile.TemporaryDirectory(dir=here) as d:
        dll=Path(d)/'cells.dll'
        subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'cells.c'],
                       cwd=here.parent/'R32',check=True)
        lib=C.CDLL(str(dll))
        try:
            lib.cells.argtypes=[I]+[C.POINTER(I)]*4
            lib.cells.restype=I
            a=lambda:(I*(n+1))()
            out=a()
            lib.cells(n,(I*(3*(n+1)))(),a(),a(),out)
        finally:
            import _ctypes
            _ctypes.FreeLibrary(lib._handle)
        return out

