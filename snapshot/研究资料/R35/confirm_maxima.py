"""Independent maximum-weight sweep and direct death certificates."""
from first_contact import I,C,cc,here,tempfile,subprocess,os,Path
from collections import Counter
import sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 4194304
assert 256<=n<=16777216
with tempfile.TemporaryDirectory(dir=here) as d:
    dll=Path(d)/'maxima.dll'
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'maxima.c'],cwd=here,check=True)
    lib=C.CDLL(str(dll))
    try:
        lib.maxima.argtypes=[I]+[C.POINTER(I)]*3
        lib.maxima.restype=I
        a=lambda:(I*(n+1))()
        best=a()
        peak=lib.maxima(n,(I*(2*(n+1)))(),a(),best)
    finally:
        import _ctypes
        _ctypes.FreeLibrary(lib._handle)
def death(t):
    z=1
    for m in range(t+1,n+1):
        z=(2*z)%m
        if not z:return m
    return None
T={t:v-1 for t,v in enumerate(best) if v}
print('horizon',n,'peak simultaneous states',peak,'distinct endpoints',len(T),'maxima',Counter(T.values()))
spikes={t:(c,death(t)) for t,c in T.items() if c>=2}
print('spike endpoints: (multiplicity maximum, first zero)',spikes)
if n>=4194304:
    expected={1503:(3,12230),2671:(2,4854),6059:(2,12230),11951:(2,460536),
              17855:(2,460536),18911:(2,155942),54223:(3,155942),
              131567:(2,460536),227099:(2,460536),229339:(2,460536),
              504799:(2,3254286),550939:(2,3254286)}
    assert {t:v for t,v in spikes.items() if t<=4194304}==expected
print('PASS independent maximum sweep')
