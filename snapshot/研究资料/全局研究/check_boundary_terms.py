"""Exponent and cardinality audit for the boundary T=2^32.
Part of the computation starts at the checkpoints of the strict-start trace.
Each new interval independently checks the required handoff value.
"""
from pathlib import Path
import ctypes as ct
from random import Random
from time import monotonic

from route import U, compile_local

here = Path(__file__).resolve().parent
T = 1 << 32
JOIN = 6984416710
M = 353617531486
C1 = 129465909326
C2 = 212089391806


def batch(lib, jobs, length):
    assert len(jobs) == 4 and 0 < length <= 1 << 29
    assert all(0 <= r <= m and m+length < 1 << 58 for m,r in jobs)
    t, x = zip(*jobs)
    out=(U*12)()
    lib.count_four((U*4)(*t), (U*4)(*x), length, out)
    return [tuple(out[3*i:3*i+3]) for i in range(4)]


def checks(lib):
    rng = Random(177356)
    for _ in range(500):
        length = rng.randrange(1, 256)
        jobs=[]
        for b in (10, 20, 36, 53):
            m = rng.randrange(1, 1 << b)
            jobs.append((m,rng.randrange(m+1)))
        for row,(m,r) in zip(batch(lib,jobs,length),jobs):
            cnt=hits=0
            for j in range(m+1,m+length+1):
                e,r = divmod(2*r,j)
                cnt += e
                hits += r <= 2
            assert row == (r,cnt,hits)
    print("checked against integer divmod", 2000, flush=True)


def main(lib):
    lib.count_four.argtypes = [ct.POINTER(U),ct.POINTER(U),U,ct.POINTER(U)]
    lib.count_four.restype = None
    checks(lib)
    handoff = {T:T, C1:C1//2+1, C2:C2//2+1}
    for line in (here/"verify_sharp_32.log").read_text(encoding="utf-8-sig").splitlines():
        row=line.split()
        if row and row[0]=="layer" and int(row[1])>=JOIN:
            handoff[int(row[1])]=int(row[-1])
    assert handoff[JOIN]==handoff[C1+2]==handoff[C2+2]==2 and handoff[M]==0
    pts=sorted(handoff)
    expected = {JOIN:2, 39554086678:2, C1+1:1, C1+2:2, C2+1:1, C2+2:2, M:0}
    assert pts[-1]==M
    # Each work item holds start, stop, current layer, value, term count, hit count.
    work=[[a,b,a,handoff[a],0,0] for a,b in zip(pts,pts[1:])]
    blocks=[]
    started=monotonic()
    while work:
        if (here/"pause_replay.flag").exists():
            print("paused",flush=True)
            return
        work.sort(key=lambda rec: rec[1]-rec[2],reverse=True)
        use=work[:4]
        length=min(1<<28, min(row[1]-row[2] for row in use))
        data=[(row[2],row[3]) for row in use]
        data += [data[-1]]*(4-len(data))
        for row,(value,cnt,hits) in zip(use, batch(lib, data, length)):
            a,b,m,r,wt,small = row
            row[2:] = m+length,value,wt+cnt,small+hits
            if row[2]==b:
                assert value==handoff[b], row
                assert row[5]==sum(a<j<=b for j in expected), row
                print("block",a,b,"out",value,"terms",row[4],"small",row[5],
                      "seconds",round(monotonic()-started,1),flush=True)
                blocks.append(row)
                work.remove(row)
    totals=[]
    for a,b in ((T,C1),(C1,C2),(C2,M)):
        terms=sum(w for x,y,_,_,w,_ in blocks if a<=x<y<=b)
        assert sum(y-x for x,y,*rest in blocks if a<=x<y<=b)==b-a
        print("segment",a,b,"length",b-a,"ones",terms,"zeros",b-a-terms,flush=True)
        totals.append(terms)
    p,q,r=totals
    g=p+q+r
    alt=p+(C2-C1-q)+r
    # Lower bound before reaching M for the paths that will continue there.
    cont=p+min(q,C2-C1-q)+min(r-1,M-C2-r+1)
    print("greedy",g,"alternative",alt,"minimum continuing count through M",cont,
          "gap",min(g,alt)-cont,flush=True)
    print("total physical steps",sum(y-x for x,y,*rest in blocks),flush=True)
    print("OK",flush=True)


if __name__=="__main__":
    with compile_local("boundary_terms",("-march=native",)) as lib:
        main(lib)
