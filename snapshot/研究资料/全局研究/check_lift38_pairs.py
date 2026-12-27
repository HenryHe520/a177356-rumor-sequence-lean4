"""Certificate of ordinary predecessors for each exceptional folded endpoint."""
from pathlib import Path
from route import compile_local
from check_reverse_witness import configure,run,PAUSE
from audit_absorbing import T,R
import argparse

def verify(file):
    rows=[list(map(int,line.split())) for line in file.read_text().splitlines()[1:]]
    needed=set(int(row.split()[1]) for row in Path("lift38_directions.tsv").read_text().splitlines()[1:])
    assert {r[0] for r in rows}==needed
    checks=0
    for d,root,opposite in rows:
        if PAUSE.exists():raise InterruptedError()
        assert 1<=root<=T
        x=root
        y=opposite
        if y:assert x+y==T+2 and 1<=y<=T
        else:assert d==512
        for i in range(T+1,R+1):
            x=2*x%i
            assert x
            if y:
                y=2*y%i
                assert y and x+y==i+2 and min(x,y)>=3
        assert x==d and y==(R+2-d if opposite else 0)
        checks+=1+bool(y)
    print("verified",len(needed),"affected endpoints",checks,"ordinary starts",flush=True)

def write(lib,file):
    answers=[]
    for row in Path("lift38_directions.tsv").read_text().splitlines()[1:]:
        _,d,count,lo,hi=map(int,row.split())
        if not count:
            assert d==512 and lo==38016 and not hi
            answers.append((d,94430822,0))
            continue
        a,c=run(lib,T,R,d,h=10)
        assert c==count
        x=min(a[:c])
        answers.append((d,x,T+2-x))
    with file.open('w',encoding='ascii',newline='\n') as f:
        print("distance","root","opposite",sep='\t',file=f)
        for r in answers:print(*r,sep='\t',file=f)
if __name__=='__main__':
    q=argparse.ArgumentParser()
    q.add_argument("--save",action="store_true")
    p=Path("lift38_pairs.tsv")
    try:
        if q.parse_args().save:
            with compile_local("reverse_witness",("-march=native",)) as lib:
                configure(lib)
                write(lib,p)
        verify(p)
    except InterruptedError:print("stopped by flag",flush=True)
