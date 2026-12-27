"""Compare terminal labels with dyadic suffix tests on completed long cells.
Uses the unchanged first-contact engine from R32."""
import ctypes as C, os, subprocess, tempfile, sys
from pathlib import Path
from collections import Counter, defaultdict
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
n=int(sys.argv[1]) if len(sys.argv)>1 else 1048576
assert 256<=n<=16777216
I=C.c_uint
def contacts():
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

def depth(M,r,h):
    A={r}
    for k in range(1,h+1):
        m=M-k
        A={v//2 for x in A for v in (x,x+m) if v%2==0}
        if not A:return k
    return h+1

def replay(s,M):
    x=1
    for m in range(s+1,M):
        x=2*x%m
        if s+1<m<M-1:assert x>2
    assert 2*x%M==2
    return 'U' if x==1 else 'V'

out=contacts()
for eligible in [True,False]:
    cells=defaultdict(dict)
    seeds=Counter()
    eventual=Counter()
    dead=opened=0
    for s in range(17,n,2):
        if eligible and s%16 not in (11,15):continue
        y,z=divmod(out[s+1],4)
        if not y:
            opened+=1
            continue
        if not z:
            dead+=1
            continue
        M=y+(z==1)
        if M>n or M-s-2<128:continue
        key='U' if z==1 else 'V'
        cells[M].setdefault(key,s)
        seeds[key]+=1
        if key=='V':
            b=M
            while True:
                v,z2=divmod(out[b],4)
                if v and z2==2:
                    assert v>b
                    b=v
                    continue
                eventual['open' if not v else ('unit' if z2==1 else 'death')]+=1
                break
    print('eligible' if eligible else 'all odd','horizon',n,'history >=128, seeds',seeds,
          'distinct M',len(cells),'both real',sum(len(v)==2 for v in cells.values()))
    print('distinct orientation counts',Counter(tuple(sorted(l)) for l in cells.values()))
    print('V next 0 or 1',eventual)
    sig=Counter()
    ambiguous=[]
    for M,labels in cells.items():
        i,j=depth(M,1,128),depth(M,M//2,128)
        assert 'U' not in labels or i==129
        assert 'V' not in labels or j==129
        sig[min(i,j)]+=1
        if min(i,j)==129:ambiguous.append((M,labels))
    print('ambiguous at h=4,8,16,32,64,128',[(h,sum(v for k,v in sig.items() if k>h)) for h in (4,8,16,32,64,128)])
    print('examples',ambiguous[:6])
    for M,labs in ambiguous:
        for lab,s in labs.items():assert replay(s,M)==lab
    for M,labs in list(cells.items())[::max(1,len(cells)//30)]:
        for lab,s in labs.items():assert replay(s,M)==lab
    print('real overlaps',[(m,l) for m,l in cells.items() if len(l)>1][:6])
if n>=460536:
    M=14784
    print('first excluded depths',depth(M,1,M-2),depth(M,M//2,M-2))
    for s in (9135,14555):
        z=1
        log=[]
        for m in range(s+1,460537):
            z=2*z%m
            if z<=2 or m==M-1:log.append((m,z))
            if z==0:break
        assert m==460536 and z==0 and (M,2) in log
        print('overlap',s,log)
print('PASS long-cell orientation and replay')
