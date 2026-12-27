"""Launch all eligible units through n, keep following after n."""
from first_contact import cc,here,tempfile,subprocess,os,Path
import sys, ctypes as C, _ctypes
n=int(sys.argv[1]) if len(sys.argv)>1 else 4194304
stop=int(sys.argv[2]) if len(sys.argv)>2 else 134217728
with tempfile.TemporaryDirectory(dir=here) as d:
    dll=Path(d)/'continuation.dll'
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'continue.c'],cwd=here,check=True)
    U=C.c_uint
    cb=C.CFUNCTYPE(None,*([U]*9))
    @cb
    def show(*args):
        print(*args,flush=True)
    live_cb=C.CFUNCTYPE(None,U,U,U,U)
    @live_cb
    def live(*args):
        print('surviving layer, residue, representative, multiplicity',*args,flush=True)
    print('layer starts dead live distinct min_live last_death witness peak',flush=True)
    lib=C.CDLL(str(dll))
    try:
        lib.follow.argtypes=[U,U,C.POINTER(U),C.POINTER(U),cb,live_cb]
        lib.follow.restype=U
        assert 32<=n<=16777216 and n%16==0 and n<=stop<=2147483647
        a=U*(3*(n//8+4))
        status=lib.follow(n,stop,a(),a(),show,live)
        assert status==0,status
    finally:
        _ctypes.FreeLibrary(lib._handle)
