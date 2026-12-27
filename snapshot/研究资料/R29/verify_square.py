"""Build two independent sweeps and check the square-history range on Windows."""
import os,sys,ctypes as c,subprocess
from pathlib import Path
from math import isqrt
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
for stem in ['cohort','ordered']:
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',stem+'.dll',stem+'.c'],
                   cwd=here,check=True)
from sqrt_scan import scan, U
lib=c.CDLL(str(here/'ordered.dll'))
ext=lib.extinction
ext.argtypes=[U,U,c.POINTER(U),c.POINTER(U)]
ext.restype=U

def manual(u):
    # Reverse test from 1, retaining every predecessor at each step.
    s=isqrt(u)
    states={1}
    for m in range(u,s,-1):
        states={v//2 for z in states if z<m for v in (z,z+m) if v%2==0}
        if not states:return False
    return True

def race(u):
    z=2
    w=u+1
    for m in range(u+2,100*u+1):
        z=2*z%m
        w=2*w%m
        if z<=2:
            assert (z,w) in [(1,1),(0,2),(2,0)]
            return m,z,w
    raise ValueError(u)

def main():
    # Direct forward exact tests for each square-root cut, up to 16640.
    sq=[]
    for s in range(4,129):
        a,b=s*s,(s+1)**2-1
        states=set(range(1,s+1))
        for m in range(s+1,b+1):
            states={2*z%m for z in states}
            if m>=a and 1 in states:sq.append(m)
            if states=={0}:break
    print('exact square histories through 16640:',sq)
    assert sq==[235,2943,6059,6619]
    for u in sq:
        event=race(u)
        assert manual(u) and event[1]!=2
        print('unit / next layer, low, diagonal:',u,event)
    current=16641
    for s in [1024,32768,524288,4194304]:
        assert s<=current
        end=(s+1)**2-1
        v=(U*s)()
        buf=(U*s)()
        d=ext(s,current,v,buf)
        del v,buf
        assert s<d<=current
        d2,hits=scan(s,current,end)
        assert d==d2 and not hits
        print('closed band',current,end,'start',s,'two extinction checks',d,d2,flush=True)
        current=end+1
    print('PASS no square probes on [16,',current-1,']')
if __name__=='__main__':main()
