"""Optional finite search and replay. Uses the Lean distribution C compiler on Windows."""
from pathlib import Path
import ctypes as c, os, subprocess
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o','chains.dll','chains.c'],
               cwd=here,check=True)
lib=c.CDLL(str(here/'chains.dll'))
I=c.c_uint
lib.search.argtypes=[I,c.POINTER(I),c.POINTER(I),c.POINTER(I)]
lib.search.restype=I
def replay(u,end):
    z=1
    unit=[u]
    marks=[]
    for m in range(u+1,end+1):
        z=2*z%m
        assert z>0
        if z==1:unit.append(m)
        if z==2 and unit[-1]+1<m and (not marks or marks[-1][0]!=unit[-1]):
            marks.append((unit[-1],m))
    return unit,marks

n=1000000
out=(I*6)()
peak=lib.search(n,(I*(6*n))(),(I*(2*n+2))(),out)
a,u,m,q,v,r=out
units,marks=replay(u,m)
assert len(marks)==a and units[-1]==m
print('limit, peak grouped states:',n,peak)
print('most completed marked edges, seed, end:',a,u,m,'units',units,'marks',marks)
units,marks=replay(v,r)
assert len(units)-1==q and marks[-1][1]==r
print('most returns before mark, seed, end:',q,v,r,'units',units,'marks',marks)
print('PASS witness replay')
