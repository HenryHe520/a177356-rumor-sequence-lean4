"""Compute the complete ordinary counts for every layer in several dyadic intervals."""
from route import compile_local,here
from math import comb
from time import monotonic
import ctypes as ct
import argparse
I=ct.c_uint32
U=ct.c_uint64
P=ct.c_void_p

def main(f,top):
    assert 10<=top<=19
    t=(2<<top)+512
    cap=top*53//100
    assert (top+4)*cap<512
    a=(I*(t+2))()
    b=(I*(t+2))()
    clock=monotonic()
    for H in [0]+list(range(top,6,-1)):
        goal=1<<H if H else 2<<top
        hist=(U*((cap+1)*512))()
        L=U()
        maxcount=U()
        while t>goal:
            if (here/'pause_replay.flag').exists():print('stopped by flag',t,flush=True);return
            e=max(goal,t-max(1,(1<<25)//t))
            assert f(t,e,cap,H,a,b,hist,ct.byref(L),ct.byref(maxcount))==1
            if (t-e)%2:a,b=b,a
            t=e
        if not H:continue
        print('layer bits',H,'counts beyond cutoff on',L.value,'layers','maximum',maxcount.value,
              'elapsed',round(monotonic()-clock,2),flush=True)
        for k in range(1,H*53//100+1):
            counts=hist[k*512:(k+1)*512]
            ideal=[comb(j-1,k-1)*2.**(-j) if j>=k else 0 for j in range(512)]
            assert sum(counts[:k])==0
            total=sum(counts)
            diff=sum(abs(c/t-p) for c,p in zip(counts,ideal))
            print('k',k,'sum',total,'per layer',total/t,'avg steps',
                  round(sum(j*v for j,v in enumerate(counts))/total,6),
                  'L1',round(diff,7), 'latest', max(j for j,c in enumerate(counts) if c),flush=True)
        if H:
            for r in range(1,t,max(1,t//4096)):
                x=r
                cost=0
                for j in range(1,513):
                    v,x=divmod(2*x,t+j)
                    cost+=v
                    if not x or cost>cap: break
                assert a[r]==(0 if x or cost>cap else cost*65536+j), (t,r,a[r],x,cost,j)
    print('checked starts',((2<<top)-1)*((2<<top)-2)//2-127*126//2,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--top',type=int,default=17)
    with compile_local('check_first_cost',('-march=native',)) as lib:
        lib.down.argtypes=[ct.c_int]*4+[P]*5
        lib.down.restype=ct.c_int
        main(lib.down,p.parse_args().top)
