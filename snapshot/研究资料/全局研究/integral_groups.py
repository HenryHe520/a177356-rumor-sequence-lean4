"""Exact height of disjoint integral masks by adding one possible endpoint."""
from route import compile_local,here
from collections import Counter
import ctypes as c
from time import monotonic
import argparse
from functools import cache
U=c.c_uint32
B=c.c_uint8
L=c.c_uint64

def weight(t,h,x):
    return sum((t+h-i)<<i for i in range(h) if x>>i&1)

def direct(h):
    n=1<<h
    good=[[] for _ in range(n)]
    # Add a bit at a time to the summand, check each starting residue.
    for t in range(n):
        sums=[0]
        for i in range(h):
            sums+=[w+((t+h-i)<<i) for w in sums]
        good[t]=[x for x,w in enumerate(sums) if x and w%n==0]
    result=[]
    for t,items in enumerate(good):
        @cache
        def f(x):
            if not x:return 0
            z=x&-x
            return 1+max(f(x^y) for y in items if y&z and (x&y)==y)
        result.append(max((f(x) for x in items),default=0))
    return result

def run(H):
    assert 1<=H<=27
    n=1<<H
    head=(U*n)()
    prev=(U*n)()
    height=(B*n)()
    mx=(B*n)()
    out=(U*3)()
    pairs=(L*2)()
    start=monotonic()
    cases=0
    with compile_local('integral_groups',('-march=native',)) as lib, \
        (here/'integral_groups.tsv').open('w',encoding='ascii',newline='\n') as f:
        add=lib.add_ends
        P=c.POINTER
        add.argtypes=[c.c_int,c.c_int,P(U),P(U),P(B),P(B),P(U),P(U),P(L)]
        add.restype=c.c_int
        print('h','maximum','height_at_last','t','last_witness','counts_from_0',
              'comparisons','compatible',sep='\t',file=f)
        for h in range(1,H+1):
            hist=(U*32)()
            assert add(H,h,head,prev,height,mx,hist,out,pairs)==0
            new,t,x=out
            levels=[i for i,u in enumerate(hist) if u]
            assert sum(hist)==1<<h
            high=max(levels)
            if h<=11:
                z=direct(h)
                assert list(mx[:1<<h])==z
                for s in range(1<<h):
                    a=head[s]
                    while a:
                        y=a>>(H-h)
                        assert weight(s,h,y)%(1<<h)==0
                        a=prev[a]
                cases+=len(z)
            assert weight(t,h,x)%(1<<h)==0
            y=x<<(H-h)
            solution=[]
            while y:
                a=head[t]
                while a and ((a&y)!=a or height[a]!=height[y]-1):a=prev[a]
                part=(a^y)>>(H-h)
                assert weight(t,h,part)%(1<<h)==0
                solution.append(part)
                y=a
            assert sum(solution)==x and len(solution)==new
            wt=','.join(format(i,'x') for i in solution)
            counts=','.join(map(str,hist[:high+1]))
            print(h,high,new,t,wt,counts,*pairs,sep='\t',file=f)
            f.flush()
            print(h,'height',high,'at last',new,'T',t,'witness',wt,'dist',counts,
                  'pairs',*pairs,'time',round(monotonic()-start,3),flush=True)
    print('direct layer checks',cases,'ok')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--last',type=int,default=25)
    opts=ap.parse_args()
    run(opts.last)
