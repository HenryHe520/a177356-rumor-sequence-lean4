"""Enumerate disjoint removable masks at t = 2^k - h, h < k."""
import argparse
from collections import Counter
import ctypes as c
from time import monotonic
from route import compile_local,here
W=c.c_ushort
Row=W*16
U=c.c_uint64

def verify(h,parts):
    assert sum(parts)==h-2
    blocks=[]
    for init in parts:
        x=init
        m=0
        for j in range(h-1,1,-1):
            y=2*x
            if y>=j:
                m|=1<<j
                y-=j
            assert 0<=y<=j-2
            x=y
            if x==0:break
        assert x==0
        assert sum(j<<j for j in range(2,h) if (m>>j)&1)==init<<h
        blocks.append(m)
    assert sum(blocks)==(1<<h)-4
    bitset=0
    for m in blocks:
        assert bitset&m==0
        bitset|=m
    assert bitset==(1<<h)-4
    return [m.bit_count() for m in blocks]


def direct_groups(h):
    allm=(1<<h)-4
    good=[]
    for x in range(4,1<<h,4):
        if sum(j<<j for j in range(2,h) if x>>j&1)%(1<<h)==0:
            good.append(x)
    def rec(x):
        if x==0:
            return Counter({0:1})
        lead=x&-x
        d=Counter()
        for y in good:
            if y&lead and y&x==y:
                for k,v in rec(x^y).items():
                    d[k+1]+=v
        return d
    return rec(allm)


def count_partitions(lib,last):
    f=lib.advance_partition
    f.argtypes=[c.c_int,c.c_int,c.POINTER(Row),c.POINTER(Row),c.c_int,
                c.POINTER(U),c.POINTER(Row)]
    f.restype=c.c_int
    cap=400000
    front=(Row*cap)()
    back=(Row*cap)()
    n=1
    best=0
    total=0
    mx=0
    start=monotonic()
    with (here/'power_partitions.tsv').open('w',encoding='ascii',newline='\n') as fp:
        print('h','height','partitions','maximal_size_count','witness',sep='\t',file=fp)
        for i in range(2,last):
            if i%64==0 and (here/'pause_replay.flag').exists():
                print('paused',i,flush=True)
                return
            counts=(U*17)()
            wit=(Row*17)()
            n=f(i,n,front,back,cap,counts,wit)
            assert n>=1 and n==sum(counts),(i,n)
            front,back=back,front
            h=i+1
            j=max(k for k,r in enumerate(counts) if r)
            parts=tuple(wit[j][:j])
            assert sum(parts)==h-2 and (1<<j)<=h-1
            if h<=17:
                assert direct_groups(h)==Counter({k:r for k,r in enumerate(counts) if r})
            total+=n;mx=max(mx,n)
            print(h,j+1,n,counts[j],','.join(map(str,parts)),sep='\t',file=fp)
            if j>best or h in [5000,10000,20000,40000,65536,last]:
                weights=verify(h,parts)
                print('h',h,'height',j+1,'carry',parts,'weights',weights,'partitions',
                      n,'max count',counts[j],'largest table',mx,'total',total,
                      'elapsed',round(monotonic()-start,2),flush=True)
                fp.flush()
                best=max(j,best)
    print('done',last,total,mx,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--last',type=int,default=65536)
    opt=ap.parse_args()
    with compile_local('power_partitions',('-march=native',)) as lib:
        count_partitions(lib,opt.last)
