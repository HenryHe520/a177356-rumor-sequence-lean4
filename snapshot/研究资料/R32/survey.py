"""Optional complete finite survey of first contacts, with independent replay."""
import ctypes as C, os, subprocess, tempfile, sys
from pathlib import Path
from collections import Counter
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
n=int(sys.argv[1]) if len(sys.argv)>1 else 1048576
assert 64<=n<=16777216
I=C.c_uint
def contacts():
    with tempfile.TemporaryDirectory(dir=here) as d:
        dll=Path(d)/'cells.dll'
        subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'cells.c'],
                       cwd=here,check=True)
        lib=C.CDLL(str(dll))
        try:
            lib.cells.argtypes=[I]+[C.POINTER(I)]*4
            lib.cells.restype=I
            a=lambda:(I*(n+1))()
            out=a()
            peak=lib.cells(n,(I*(3*(n+1)))(),a(),a(),out)
            print('horizon',n,'peak',peak,flush=True)
        finally:
            import _ctypes
            _ctypes.FreeLibrary(lib._handle)
        return out
def replay(x):
    z=2
    for m in range(x+1,n+1):
        z=2*z%m
        if z<=2:return 4*m+z
    return 0
out=contacts()
for i in range(18,min(514,n+1),2):
    assert out[i]==replay(i)
for i in range(18,n+1,2*max(1,n//80)):
    assert out[i]==replay(i)
print('all even starts',Counter((z%4 if z else 'open') for z in out[18::2]))
freq=Counter()
examples={}
hist=Counter()
shortest={}
for u in range(27,n,4):
    if u%16 not in (11,15):continue
    x=u+1
    c=[]
    m=0
    while True:
        y,z=divmod(out[x],4)
        if not y or z==0:
            hist[len(c),'open' if not y else 'dead']+=1
            break
        assert y>x
        if z==2:
            m+=1
            x=y
        else:
            assert y%16 in (11,15)
            c.append(m)
            if len(c)==1:freq[m]+=1
            examples.setdefault(tuple(c),u)
            if any(c[:-1]):
                a=sum(w<<i for i,w in enumerate(c[1:]))
                b=2**(len(c)-1)
                if a and (len(c) not in shortest or a<shortest[len(c)][0]):
                    shortest[len(c)]=(a,b,u,tuple(c))
            x=y+1
            if x>n:
                hist[len(c),'open']+=1
                break
            m=0
print('eligible first complete edge by count',sorted(freq.items()))
print('complete returns per seed with reason for stopping',sorted(hist.items()))
print('word count',len(examples),'minimum positive A and B',shortest)
def witness(c):
    u=examples[c]
    x=u+1
    events=[]
    for m in c:
        for z in [2]*m+[1]:
            assert replay(x)==out[x]
            y,b=divmod(out[x],4)
            assert b==z
            events.append((y,z))
            x=y+(z==1)
    print('witness',u,c,events)
for key in [sum,len,lambda c:sum(bool(i) for i in c),lambda c:(min(c),len(c))]:
    if examples:witness(max(examples,key=key))
if shortest:witness(shortest[max(shortest)][3])
print('PASS first contacts and replay')
