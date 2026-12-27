"""All short signed words, their first-zero correspondence, and Fourier bounds."""
from math import comb
from collections import Counter,defaultdict
from itertools import product
from random import Random
from pathlib import Path
import numpy as np
from cmath import exp

def test(h,R):
    M=1<<h
    b=h//2
    d=h-b
    def phase():return exp(2j*np.pi*R.random())
    f={u:phase() for u in product((-1,0,1),repeat=d)}
    g={v:phase() for v in product((-1,0,1),repeat=b)}
    vec=np.zeros((3,M),complex)
    hist=Counter()
    count=0
    for y in product((-1,0,1),repeat=h):
        if not y[0]:continue
        odd=sum(v<<i for i,v in enumerate(y))
        W=sum((i*v)<<i for i,v in enumerate(y))
        m=W*pow(odd,-1,M)%M
        s=8*M+(m-h)%M
        v=0
        signs=[]
        for i,j in enumerate(y):
            if j:signs.append(j)
            v+=(s+h-i)*j
            assert v%2==0
            v//=2
            assert 0<abs(v)<s+h-i-1
        assert v==((s+h)*odd-W)//M and v*signs[-1]>0
        r=len(signs)
        J=sum(a!=b for a,b in zip(signs,signs[1:]))
        if v>0:hist[r,J]+=1
        weight=2.**(-r)
        u,v=y[:d],y[d:]
        vec[0,m]+=weight
        vec[1,m]+=weight*f[u]*g[v]
        vec[2,m]+=weight*((sum(u)%3==2) and sum(v)<2)
        count+=1
    for r in range(1,h+1):
        for j in range(r):
            assert hist[r,j]==comb(h-1,r-1)*comb(r-1,j)
    for a,z in ((.5,.75),(.4,1.),(.7,0.),(.5,1.)):
        avg=sum(c*a**r*z**j for (r,j),c in hist.items())/M
        assert abs(avg-a*(1+a*(1+z))**(h-1)/M)<1.e-12
    A=abs(np.fft.fft(vec,axis=1))/M
    assert abs(A[0,0]-.5)<1.e-12
    for k in range(1,M):
        v=(k&-k).bit_length()-1
        assert np.all(A[:,k]<=.5*(5/8)**(.5*max(0,b-v-3))+1.e-12)
    return count,3*(M-1)

def fixedinteger():
    checks=0
    for h in range(1,10):
        prefixes=defaultdict(Counter)
        for x in product((-1,0,1),repeat=h):
            y=[z for z in x if z]
            if not y:continue
            w=sum(v<<j for j,v in enumerate(x))
            prefixes[w][len(y),sum(a!=b for a,b in zip(y,y[1:]))]+=1
        for a,z in ((.5,.75),(.4,1.),(.7,0.),(.6,.4)):
            for u in range(1,h+1):
                for hist in prefixes.values():
                    val=sum(v*a**r*z**j for (r,j),v in hist.items() if r>=u)
                    assert val<=2*a*(a*(1+z))**(u-1)+1.e-12
                    checks+=1
    print('fixed integer tail checks',checks,flush=True)

def main():
    R=Random(1901)
    fixedinteger()
    n=f=0
    for h in range(1,13):
        if Path('pause_replay.flag').exists():return
        a,b=test(h,R)
        n+=a
        f+=b
        print('bits',h,'words',a,'nonzero frequency checks',b,flush=True)
    print('total',n,f,flush=True)
if __name__=='__main__':main()
