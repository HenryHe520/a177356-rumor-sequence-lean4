from pathlib import Path
import os,sys,tempfile,ctypes as C,subprocess,_ctypes

here=Path(__file__).resolve().parent
cc=Path.home()/'.elan/toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
with tempfile.TemporaryDirectory(dir=here) as d:
    dll=Path(d)/'scan.dll'
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'scan.c'],check=True,cwd=here)
    lib=C.CDLL(str(dll))
    try:
        U=C.c_ulonglong
        lib.scan.argtypes=[U,U,C.POINTER(U)]
        lib.scan.restype=U
        for j,last in [(4,8),(6,14),(26,32),(206,12230),(1715822,1449322158)]:
            x=(U*15)()
            assert lib.scan(j,last,x)==0
            assert x[12]==last and x[13]==last and x[14]==0
            assert sum(x[:4])==(last-j)//2
            if j==1715822:assert (x[10],x[11])==(7,4)
            print('j',j,'end',last,'pairs',sum(x[:4]),'modes',x[:4],'switches',x[4],
                  'nondecreasing',x[5],'first at',x[6],'max rise',x[7],'max switch cost',x[8],
                  'last below initial',x[9],'V',x[10],'unit returns',x[11],flush=True)
    finally:
        _ctypes.FreeLibrary(lib._handle)
print('PASS local ranks, active floor, full replay')
