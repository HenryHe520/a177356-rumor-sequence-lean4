"""Locate the first complementary layer of the two surviving groups."""
from first_contact import cc,here,Path,subprocess,tempfile,os,C
import _ctypes
with tempfile.TemporaryDirectory(dir=here) as d:
    src=Path(d)/'fold.c'
    src.write_text("""
typedef unsigned int U;
__declspec(dllexport) U fold(U m, U stop, U x, U y, U *a) {
    while(m<=stop){
        if(x==y || !x || !y)return 0;
        if(x+y==m+2){a[2]=x;a[3]=y;return m;}
        a[0]=x;a[1]=y;
        m++;
        x=2*x%m;
        y=2*y%m;
    }
    return 0;
}
""",encoding="ascii")
    dll=Path(d)/'fold.dll'
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),str(src)],cwd=here,check=True)
    lib=C.CDLL(str(dll))
    try:
        I=C.c_uint
        lib.fold.argtypes=[I,I,I,I,C.POINTER(I)]
        lib.fold.restype=I
        a=(I*4)()
        t=lib.fold(2**24,2**27,1764296,10084522,a)
        assert t>2**24 and t%2==0 and a[2]+a[3]==t+2
        assert 2*a[0]%t==a[2] and 2*a[1]%t==a[3]
        assert a[0]+a[1] in (t//2+1,3*t//2+1)
        print('first complementary layer since 2^24',t,'previous',a[:2],'after',a[2:])
    finally:
        _ctypes.FreeLibrary(lib._handle)
