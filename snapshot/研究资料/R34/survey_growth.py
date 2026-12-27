"""Sweep all eligible starts, using the R32 first-contact engine."""
import ctypes as C, os, subprocess, tempfile, sys
from pathlib import Path
from collections import Counter, defaultdict
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
n=int(sys.argv[1]) if len(sys.argv)>1 else 4194304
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

from math import prod
out=contacts()
patterns=defaultdict(Counter)
witness={}
endings=Counter()
for s in range(27,n,4):
    if s%16 not in (11,15):continue
    x=s+1
    c=[]
    r=0
    while x<=n:
        M,b=divmod(out[x],4)
        if not M or b==0:
            endings[len(c),'zero' if M else 'open']+=1
            break
        assert M>x
        if b==2:
            r+=1
            x=M
        else:
            assert M%16 in (11,15)
            c.append(r)
            r=0
            x=M+1
            patterns[len(c)][tuple(c)]+=1
            witness.setdefault(tuple(c),(s,M))
    else:endings[len(c),'open']+=1

def score(c):return prod(2**x+2 for x in c)
def check(c):
    u,m=witness[c]
    z=1
    d=[]
    v=0
    for j in range(u+1,m+1):
        p=z
        z=2*z%j
        assert z
        if z==1:d.append(v);v=0
        if z==2 and p!=1:v+=1
    assert z==1 and tuple(d)==c
    return u,m

print('horizon',n,'seeds',sum(endings.values()),'by number of completed segments and outcome',sorted(endings.items()))
for k in sorted(patterns):
    w=patterns[k]
    b=max(w,key=score)
    print('segments',k,'seeds with at least k',sum(w.values()),'distinct words',len(w),
          'with repeats',sum(count for c,count in w.items() if sum(c)),
          'minimum F',min(map(score,w)),'maximum F',score(b),'digits',b,'seed/end',check(b))
    for c in w:
        assert 3**k*4**sum(c)<=score(c)*3**sum(c)
        assert score(c)<=3**k*2**sum(c)
        assert (score(c)&-score(c)).bit_length()-1==sum((x>0)+(x==1) for x in c)
print('largest single repeat count',max(max(c) for c in witness))
print('PASS growth bounds and direct witness replay')
