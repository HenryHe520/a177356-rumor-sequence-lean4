"""Diagnostics for the genealogy at a reachable endpoint. See matching() for a second implementation."""
from collections import Counter,defaultdict
from contextlib import contextmanager
import ctypes as ct
from math import log,sqrt
from random import Random
import sys
from route import compile_local
from check_colored_words import matching,F


@contextmanager
def iterator(bits):
    assert bits%64==0
    n=bits//64
    W=ct.c_uint64
    P=ct.POINTER(W)
    def row(z):
        return (W*n).from_buffer_copy(z.to_bytes(8*n,'little'))
    with compile_local('sample_histories',(f'-DBITS={bits}',)) as lib:
        f=lib.histories
        f.argtypes=P,P,ct.c_int,ct.c_int,P
        f.restype=ct.c_int
        out=(W*(n*bits*8))()
        def words(s,x,h=None):
            nonlocal out
            h=h or bits
            while True:
                count=f(row(s),row(x),h,len(out)//n,out)
                if count<0: raise ValueError(h)
                if count: break
                out=(W*(2*len(out)))()
            raw=ct.string_at(out,8*n*count)
            return [int.from_bytes(raw[j:j+8*n],'little') for j in range(0,len(raw),8*n)]
        yield words


def exact(words):
    count=nodes=0
    for h in range(1,8):
        Q=1<<h
        for s in range(Q):
            t=3*Q+s-h
            origins=defaultdict(list)
            for y in range(1,t+1):
                p=[y]
                for i in range(t+1,t+h+1): p.append(2*p[-1]%i)
                if 1<=p[-1]<=Q: origins[p[-1]].append(p)
            for z,paths in origins.items():
                x=sum((2*p0-p1)//j << (t+h-j)
                      for j,(p0,p1) in enumerate(zip(paths[0],paths[0][1:]),t+1))
                xs=words(s,x,h)
                assert sorted(xs)==sorted(matching(s,h,x))
                assert len(paths)==len(xs)
                for j in range(h+1):
                    k=h-j
                    actual=Counter(p[j] for p in paths)
                    predicted=Counter((z+F(t+h,u%2**k))//2**k for u in xs)
                    assert predicted==actual
                    nodes+=len(actual)
                count+=1
    print('Exact reachable residues and total nodes checked',count,nodes,flush=True)


def sample(words,h,n,rng):
    pos=(h//4,h//2,3*h//4)
    total=[0.]*len(pos)
    prob=[0.]*len(pos)
    eq=[0.]*len(pos)
    pair=[0.]*len(pos)
    cross=0.
    for i in range(n):
        s,x=rng.getrandbits(h),rng.getrandbits(h)
        xs=words(s,x)
        if i<4:
            assert sorted(xs)==sorted(matching(s,h,x))
        assert x in xs
        m=len(xs)
        counts=[]
        for j,g in enumerate(pos):
            mask=(1<<(h-g))-1
            a=Counter(y&mask for y in xs)
            total[j]+=len(a)
            counts.append(len(a))
            prob[j]+=len(a)==1
            eq[j]+=sum(v*v for v in a.values())/m**2
            pair[j]+=len(a)==2
        cross+=counts[1]==1 and counts[0]==2
    print('H',h,'planted trials',n,'scale 1/4,1/2,3/4. Empirical and limit',flush=True)
    for j,g in enumerate(pos):
        d=g/h
        obs=[total[j]/n,prob[j]/n,pair[j]/n,eq[j]/n]
        lim=[2/d-1,d*d,2*d*d*(1-d),2*d*(1-d+d*log(d))/(1-d)**2]
        print('%.2f'%d,'   '.join('%.5f / %.5f'%(x,y) for x,y in zip(obs,lim)),flush=True)
    # In the size-biased law the only branch splits according to the size-biased geometric law.
    print('P(K_half=1, K_quarter=2) %.5f / %.5f'%(cross/n,1/16),flush=True)


if __name__=='__main__':
    rng=Random(2512202608)
    print('Columns: mean K, P(K=1), P(K=2), chance two origins agree by this point',flush=True)
    for h,n in [(64,30000),(256,15000),(512,5000)]:
        with iterator(h) as words:
            if h==64: exact(words)
            sample(words,h,n if '--quick' not in sys.argv else 20,rng)
