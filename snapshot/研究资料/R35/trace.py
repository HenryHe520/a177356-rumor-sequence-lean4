"""Independently trace the representatives of all surviving groups."""
from first_contact import cc,here,Path,subprocess,tempfile,os,C
import sys,_ctypes
stop=int(sys.argv[1]) if len(sys.argv)>1 else 2**32
assert 2**27<=stop<2**62
rows=[list(map(int,x.split()[-4:])) for x in (here/'continuation_full.log').read_text(encoding='utf-8-sig').splitlines() if x.startswith('surviving layer')]
assert len(rows)==2 and sum(v[-1] for v in rows)==168256
with tempfile.TemporaryDirectory(dir=here) as d:
    dll=Path(d)/'trace.dll'
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'trace.c'],cwd=here,check=True)
    W=C.c_ulonglong
    cb=C.CFUNCTYPE(None,W,W,W)
    @cb
    def hit(m,z,v):
        print('hit',m,z,'from',v,flush=True)
    lib=C.CDLL(str(dll))
    try:
        lib.trace.argtypes=[W,W,W,cb]
        lib.trace.restype=W
        for layer,z,u,count in rows:
            print('unit',u,'represents',count,'at',layer,flush=True)
            assert lib.trace(u,layer,1,hit)==z
            print('checkpoint matched',z,flush=True)
            r=lib.trace(layer,stop,z,hit)
            print('stop requested',stop,'last residue',r,flush=True)
        print('replaying extremal prefixes through their checkpoint',flush=True)
        for u,target in [(1715823,64991392),(1937547,69226338),(1324955,64991392),(1414139,64991392)]:
            print('unit',u,flush=True)
            assert lib.trace(u,2**27,1,hit)==target
        print('PASS direct replay',flush=True)
    finally:
        _ctypes.FreeLibrary(lib._handle)
