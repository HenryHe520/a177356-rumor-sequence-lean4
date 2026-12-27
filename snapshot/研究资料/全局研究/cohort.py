"""Maintain exact counts by completed segments and current mirrors across merges."""
import ctypes as ct
from collections import Counter, defaultdict
from time import perf_counter
from pathlib import Path
import sys

from route import compile_local

U,W=ct.c_uint32,ct.c_uint64


class Info(ct.Structure):
    _fields_=[('n',U),('used',U),('launched',U),('dead',U*6),('witness',U*6),
              ('last',U),('second',U),('at',U),('events',U),('work',W)]


def census(limit,endpoints,block=64,all_odd=False):
    cap=32768
    mask=4*cap-1
    hcap=2**21
    a=((U*13)*cap)()
    ys=(U*cap)()
    mins=(U*cap)()
    table=(U*(mask+1))()
    hits=((U*3)*hcap)()
    info=Info()
    info.n=1 if all_odd else 8
    marked=Counter()
    best={}
    with compile_local('cohort',('-march=native',)) as lib:
        p=ct.c_void_p
        lib.cohort.argtypes=[p,p,U,p,p,p,U,p,U,U,U,U,U]
        lib.cohort.restype=ct.c_int
        for end in endpoints:
            assert 16<end<=2**31 and end%2==0
            result=lib.cohort(ct.byref(info),a,cap,ys,mins,table,mask,hits,hcap,limit,end//2,block,255 if all_odd else 65)
            if result==6:
                print('WITNESS',info.second,info.at,flush=True)
                return
            assert result==0,result
            assert info.n==end//2
            pairs=[]
            for i in range(info.used):
                y,*fields=a[i]
                pairs.append((2*y,tuple(fields[:6]),tuple(fields[6:])))
            assert len({r for r,_,_ in pairs})==len(pairs)
            assert all(0<r<end and sum(x)>0 for r,x,s in pairs)
            assert all((not x[j])==(not s[j]) for r,x,s in pairs for j in range(6))
            totals=[sum(x[j] for r,x,s in pairs) for j in range(6)]
            assert sum(info.dead)+sum(totals)==info.launched
            for i in range(info.events):
                t,n,s=hits[i]
                marked[t]+=n
                best[t]=min(best.get(t,s),s)
            assert sum(marked.values())==sum(totals[3:])+sum(info.dead[3:])
            yield info,pairs,totals,marked,best


def save(path,groups):
    with path.open('w',encoding='ascii',newline='\n') as f:
        print('r m0 m1 m2 m3 m4 m5 s0 s1 s2 s3 s4 s5',file=f)
        for r,x,s in sorted(groups):
            print(r,*x,*s,file=f)


def main():
    exp=int(sys.argv[1]) if len(sys.argv)>1 else 27
    end=int(sys.argv[2]) if len(sys.argv)>2 else 31
    block=int(sys.argv[3]) if len(sys.argv)>3 else 64
    all_odd='--all-odd' in sys.argv[4:]
    stem=('odd_' if all_odd else 'cohort_')+str(exp)
    if all_odd: print('all odd s >= 3',flush=True)
    assert 5<=exp<=end<=31
    limit=1<<exp
    print('limit',limit,'through at most',1<<end,'batch of pairs',block,flush=True)
    endpoints=[1<<i for i in range(5,exp+1)]
    endpoints+=sorted(set([limit+min(1<<h,limit) for h in (12,16,20,24) if end>exp]+
                          [1<<i for i in range(exp+1,end+1)]))
    begin=perf_counter()
    old=set()
    reached=False
    for info,pairs,totals,marks,seeds in census(limit,endpoints,block,all_odd):
        m=2*info.n
        assert info.launched==(min(limit,m)//2-1 if all_odd else min(limit,m)//8-2)
        if not all_odd and 22<=exp and m==2**22:
            assert sum(info.dead)==192935 and info.used==1438
            assert set(marks).issubset({1503,2671,6059,11951,17855,18911,54223,131567,227099,229339,504799,550939})
            assert sum(marks.values())==208
        for n in sorted(set(marks)-old):
            print('marked',n,marks[n],seeds[n],flush=True)
        old=set(marks)
        print('at',m,'starts',info.launched,'live',sum(totals),'groups',info.used,
              'dead',sum(info.dead),'last',info.last,'marked starts',sum(marks.values()),
              'live by type',*totals,'dead by type',*info.dead,
              'pairs',info.work,'sec',round(perf_counter()-begin,2),flush=True)
        if m==limit:
            save(Path(stem+'_cut.txt'),pairs)
        if m>=limit and info.used<=20 and info.used:
            save(Path(stem+'_'+str(m)+'.txt'),pairs)
        if m>=limit and not info.used:
            reached=True
            break
    if reached:
        print('COMPLETE all starts died; no second completed segment in cohort',limit)
        print('latest death',info.last,'dead witnesses by type',*info.witness)
    else:
        print('end without full extinction',flush=True)


if __name__=='__main__':
    main()
