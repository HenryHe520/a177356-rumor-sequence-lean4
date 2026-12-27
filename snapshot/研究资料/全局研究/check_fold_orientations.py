"""Replay all ordinary orientations in parallel from a verified folded layer."""
from route import compile_local, U, here
from time import monotonic
from random import Random
import ctypes as ct

START=212089391806
STOP=here/'pause_replay.flag'

def run8(lib,m,end,initial,chunk=1<<26,log=False):
    assert len(initial)<=8 and m%2==end%2==chunk%2==0 and 0<m<=end<1<<60
    assert all(0<=v<=m for v in initial)
    p=(U*8)(*initial)
    old=(U*8)()
    out=[]
    deaths=[None]*len(initial)
    base=m
    start=monotonic()
    last=m
    if log:print('ordinary start',m,list(initial),flush=True)
    while m<end and any(p):
        if STOP.exists():raise InterruptedError
        goal=min(end,m+chunk)
        vals=tuple(p)
        m=lib.eight(m,goal,p,old)
        assert base<m<=goal
        ev=False
        for i,v in enumerate(p[:len(initial)]):
            if vals[i] and v<=2:
                u=2*old[i]%(m-1)
                assert v==2*u%m and v in (0,2)
                t='Z' if not v else ('U' if u==1 else 'V')
                out.append((m,i,t,old[i],u,v))
                ev=True
                if log:print('event',*out[-1],round(monotonic()-start,2),flush=True)
                if not v:deaths[i]=m
        assert ev or m==goal
        if log and (ev or m-last>=1<<34 or m==end):
            print('state',m,list(p)[:len(initial)],round(monotonic()-start,2),flush=True)
            last=m
    return list(p)[:len(initial)],out,deaths

def check(lib):
    rnd=Random(37)
    count=points=0
    for t in list(range(4,164,2))+[1<<35,1<<37,1<<41,START]:
        for k in range(8):
            v=[rnd.randrange(1,t+1) for _ in range(8)]
            if not k:v[0:4]=[1,t,t//2,t//2+1]
            end=t+2*rnd.randrange(1,400)
            x,events,_=run8(lib,t,end,v,2*rnd.randrange(1,100))
            a=[]
            for m in range(t+2,end+1,2):
                for i,w in enumerate(v):
                    u=2*w%(m-1)
                    z=2*u%m
                    if w and z<=2:a.append((m,i,'Z' if not z else ('U' if u==1 else 'V'),w,u,z))
                    v[i]=z
                    points+=2
            assert (x,events)==(v,a)
            count+=1
    print('checked',count,points,flush=True)

def from_record():
    line=next(row for row in (here/'fold_product37.log').read_text(encoding='utf-8-sig').splitlines()
              if row.startswith('list '+str(START)+' '))
    entries=list(map(int,line.split('[')[1].strip(']').split(',')))
    assert len(entries)==int(line.split()[2])==4
    vals=[]
    for y in entries:
        for x in (2*y,START+2-2*y):
            if x not in vals:vals.append(x)
    assert len(vals)==7 and vals[0]==START//2+1
    return vals

if __name__=='__main__':
    with compile_local('fold_orientations',('-march=native',)) as lib:
        lib.eight.argtypes=[U,U,ct.c_void_p,ct.c_void_p]
        lib.eight.restype=U
        check(lib)
        try:
            x,ev,d=run8(lib,START,1<<43,from_record(),log=True)
            assert d[0]==353617531486
            print('ordinary first zeros',d,flush=True)
            if not any(x):print('upper bound',max(d),flush=True)
        except InterruptedError:print('stopped by flag',flush=True)
