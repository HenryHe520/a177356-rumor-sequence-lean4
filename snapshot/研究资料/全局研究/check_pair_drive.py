"""Check common input evolution, including the inverse and the two edge inputs."""
from collections import Counter
import ctypes as ct
from itertools import product
from math import sqrt
import sys
import numpy as np
from route import compile_local


def image(t,bits):
    v=tuple(range(t))
    for i,x in enumerate(bits,t+1):
        v=tuple((2*y+x)%i for y in v)
    return v


def inverse(old,n):
    # Row key (difference,second state). Counts, not probabilities.
    q=Counter()
    for x in range(n):
        for y in range(n):
            k=y-x
            if not k: continue
            for b,c in product((0,1),repeat=2):
                j=k+n*(b-c)
                if not j%2:
                    q[k,x]+=old[j//2,(x+n*c)//2]
    return +q


def test(lib):
    total=steps=0
    for t in range(2,10):
        n=t+10
        direct=[Counter() for _ in range(t*t)]
        images=[image(t,bits) for bits in product((0,1),repeat=10)]
        for z in images:
            for u in range(t):
                for v in range(u):
                    if z[u]!=z[v]:
                        direct[t*u+v][z[u]-z[v],z[v]]+=1
                    total+=1
        for u in range(t):
            for v in range(u):
                old=Counter({(u-v,v):1})
                flux=run(lib,t,u,v,n)
                for i in range(t+1,n+1):
                    new=inverse(old,i)
                    hit=sum(z for (k,x),z in old.items() if 2*abs(k)==i)
                    assert new.total()==2*(old.total()-hit)
                    assert flux[i]==hit/(1<<(i-1-t))
                    old=new
                    steps+=1
                assert old==direct[t*u+v]
    print('Direct pair inputs, checked inverse steps',total,steps,flush=True)
    t=4
    cases={}
    for bits in product((0,1),repeat=6):
        v=image(t,bits)
        cases.setdefault(len(set(v)),(bits,v))
    print('t=4, n=10, examples by number of distinct images',cases)
    assert len(set(image(t,(0,)*6)))==2 and 1 in cases
    print('t, first common layer for zeros and ones (0 if >1e5)')
    for t in (2,3,4,5,12,23,32,71,144,250,512,1023):
        ans=[]
        for bit in (0,1):
            state=set(range(t))
            for i in range(t+1,100001):
                state={(2*x+bit)%i for x in state}
                if len(state)==1:
                    ans.append(i)
                    break
            else: ans.append(0)
        print(t,*ans,flush=True)


def run(lib,t,u,v,n):
    a=np.zeros((n,n))
    b=np.zeros_like(a)
    f=np.zeros(n+1)
    lib.alive(t,u,v,n,a,b,f)
    assert f[1::2].sum()==0
    assert np.isclose((b if (n-t)%2 else a).sum()+f.sum(),1)
    return f


def simulate(lib,n):
    t=4
    f=run(lib,t,1,0,n)
    S=1.-f.cumsum()
    print('Double precision. Common input t=4 pair=(1,0)')
    print('m S_m S_m*sqrt(m/t) S_m/S_(m/2) sum_hazard_over_last_half_arithmetic')
    m=16
    while m<=n:
        print(m,*(f'{z:.10g}' for z in (S[m],S[m]*sqrt(m/t),S[m]/S[m//2],
             np.sum(f[m//2+1:m+1]/S[m//2:m]))),flush=True)
        m*=2


if __name__=='__main__':
    with compile_local('pair_drive',('-march=native',)) as lib:
        ptr=np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
        lib.alive.argtypes=[ct.c_int]*4+[ptr]*3
        lib.alive.restype=None
        test(lib)
        simulate(lib,int(sys.argv[1]) if len(sys.argv)>1 else 1024)
