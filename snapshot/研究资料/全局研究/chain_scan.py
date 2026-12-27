"""Look for two completed segments with at least two mirrors on one actual path."""
import ctypes as ct
from collections import Counter
from random import Random
import sys
from time import perf_counter
from route import compile_local

U=ct.c_uint32
W=ct.c_uint64


class Stats(ct.Structure):
    _fields_=[(x,W) for x in ['active','launched','events','peak','work','through']]


def layer_list(exponent,per_band,seed):
    rnd=Random(seed)
    for j in range(4,exponent):
        base=1<<j
        num=base//8
        indices=range(num) if not per_band or num<=per_band else sorted(rnd.sample(range(num),per_band))
        for i in indices:
            yield base+16*(i//2)+11+4*(i%2)


def scan(layers,endpoints,batch=256):
    cap=65536
    mask=4*cap-1
    ecap=2**21
    x=(U*cap)()
    lo=(U*cap)()
    slot=(U*(mask+1))()
    states=((U*3)*cap)()
    events=((U*3)*ecap)()
    stats=Stats(0,0,0,0,0,16)
    seeds=None if isinstance(layers,int) else (U*len(layers))(*layers)
    total=layers if seeds is None else len(layers)
    old=0
    with compile_local('chain_scan') as lib:
        ptr=ct.c_void_p
        lib.scan.argtypes=[U,U,U,ptr,U,ptr,U,ptr,ptr,ptr,U,ptr,U,ptr]
        lib.scan.restype=ct.c_int
        for end in endpoints:
            assert end%2==0 and stats.through<=end<2**31
            result=lib.scan(stats.through,end,batch,seeds,total,states,cap,x,lo,
                            slot,mask,events,ecap,ct.byref(stats))
            assert result==0,result
            found=sorted(set(tuple(events[i]) for i in range(old,stats.events)))
            old=stats.events
            yield stats,[tuple(states[i]) for i in range(stats.active)],found


def main():
    exponent=int(sys.argv[1]) if len(sys.argv)>1 else 28
    per_band=int(sys.argv[2]) if len(sys.argv)>2 else 1024
    seed=int(sys.argv[3]) if len(sys.argv)>3 else 177356
    batch=int(sys.argv[4]) if len(sys.argv)>4 else 256
    assert 5<=exponent<=30
    starts=list(layer_list(exponent,per_band,seed)) if per_band else (1<<exponent)//8-2
    total=len(starts) if per_band else starts
    print('eligible odd layers',total,'per octave',per_band,'seed',seed,'batch',batch,flush=True)
    ts=perf_counter()
    endpoints=[1<<k for k in range(5,exponent+1)]
    for stats,states,found in scan(starts,endpoints,batch):
        # Terminal layer of the newly completed segment, original seed,
        # number of completed segments with >=2 mirrors.
        for t,s,j in found: print('event',t,s,j,flush=True)
        print('at',stats.through,'starts',stats.launched,'live groups',stats.active,
              'peak',stats.peak,'ops',stats.work,'scores',sorted(Counter(z[2] for z in states).items()),
              'sec',round(perf_counter()-ts,3),flush=True)
        for r,s,level in states:
            if level==5:
                print('pending',stats.through,s,r,level,flush=True)
        if any(j>=2 for t,s,j in found):
            print('WITNESS',min(a for a in found if a[2]>=2),flush=True)
            return
    assert stats.launched==total
    print('END no second completed segment through cutoff',stats.through,flush=True)


if __name__=='__main__':
    main()
