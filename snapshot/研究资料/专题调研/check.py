"""Integer checks of the three surveys. Standard library only."""
from math import gcd
from itertools import product
from pathlib import Path
import re,subprocess,shutil,os
def audit():
    here=Path(__file__).resolve().parent
    exe=Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
    lean=os.environ.get('LEAN') or (str(exe) if exe.is_file() else shutil.which('lean'))
    if not lean: raise SystemExit('Set LEAN to the path of lean 4.33.1')
    print(subprocess.check_output([lean,'--version'],encoding='utf-8').strip())
    for filename,thm in [('Reflection.lean','ReflectionSurvey.hit_iff_break'),('CostBarrier.lean','CantorSurvey.impossible')]:
        src=(here/filename).read_text(encoding='utf-8')
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
        log=subprocess.check_output([lean,'-j','2',filename],cwd=here,encoding='utf-8')
        assert thm in log and 'sorryAx' not in log and 'warning' not in log
        print(log.strip())
def arithmetic():
    total=0
    for m in range(4,1025):
        for a in range(3,m):
            b=m+2-a
            u,v=2*a%(m+1),2*b%(m+1)
            assert (u+v!=m+3)==(u<=2)==(v<=2)
            total+=1
    print('complement checks',total)
    total=0
    for h in range(1,15):
        for p in range(1,2**h,2):
            for shift in (1,2):
                j=max(3,h)|1
                while True:
                    A=j+2
                    B=(j+2-shift)<<shift
                    M=p<<(j+1-h)
                    if M>=A*B:break
                    j+=2
                assert gcd(A,B)==1
                b=(M*pow(B,-1,A))%A
                a=(M-b*B)//A
                assert a>=0 and (a*A+b*B)*(1<<h)==p<<(j+1)
                total+=1
    print('dyadic constructions (adjacent or two odd positions)',total)
    for j in range(3,4097):
        R=2*(j+2)
        assert 4*j>R>=2*(j+1)
        assert R-2*(j+1)==2
        k=j+1
        while k+2>1<<(k+1-j):k+=1
        assert k-j>=2
        if k+2==1<<(k+1-j):
            t=k+1-j
            assert j==2**t-t-1
        if j==3:assert k+2<1<<(k+1-j)
    print('single carries checked',4094)

def tensor(u,units):
    # Enumerate positive paths for the marked residual-2 coefficient.
    end=units[-1]+1
    live=[((u+1)//2,0)]
    for m in range(u,end+1):
        live=[(2*x-m*b,w*2+b) for x,w in live for b in (0,1) if 1<=2*x-m*b<=m+1]
        assert len(set(x for x,w in live))<=2
    words=[w for x,w in live if x==2]
    n=len(units)-1
    assert len(words)==2**n
    def project(w,i):
        return tuple((w>>(end-s-i))&1 for s in units[:-1])
    triples=[(project(w,0),tuple(1-b for b in project(w,1)),tuple(1-b for b in project(w,2))) for w in words]
    assert all(a==b==c for a,b,c in triples)
    assert set(t[0] for t in triples)==set(product((0,1),repeat=n))
    # Each chronological cut factors into groups of identical suffix supports.
    peak=0
    for width in range(end-u+2):
        rows={}
        for w in words:rows.setdefault(w>>width,set()).add(w%2**width)
        supports={frozenset(s) for s in rows.values()}
        assert len(supports)<=2
        peak=max(peak,len(supports))
    print('unit',u,'complete segments',n,'diagonal size',len(words),'maximum nonempty row types',peak)
if __name__=='__main__':
    audit()
    arithmetic()
    tensor(207,[207,219,1503,2943,6059,6619])
    print('PASS')
