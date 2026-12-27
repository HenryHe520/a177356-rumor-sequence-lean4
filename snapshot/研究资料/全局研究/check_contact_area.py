"""The zero-fibre area and the last zero-fibre size. Includes checks against
actual positive integer starts on both sides, not relying on inverse code."""
import ctypes as ct
from route import compile_local, here
from math import sqrt,cosh,sinh
import numpy as np

U=ct.c_uint64
I=ct.c_uint
PTR=ct.POINTER(U)
def arr(x):
    return x.ctypes.data_as(PTR)

def batch(f,levels,h):
    cap=max(1024,h*6)
    out=np.empty((len(levels),3),dtype=np.uint64)
    while True:
        work=np.empty((2,cap,(h+63)//64),dtype=np.uint64)
        code=f(len(levels),h,cap,arr(levels),arr(work),arr(out))
        if code==0:return out
        assert code==-1
        cap*=2

def allsmall(f):
    words=raw=0
    for h in range(1,14):
        n=1<<h
        X=np.arange(n)
        W=sum(((X>>j)&1)*(j<<j) for j in range(h))
        levels=np.arange(n,dtype=np.uint64).reshape(n,1)
        out=batch(f,levels,h)
        odd=[]
        for j in range(1,h+1):
            idx=X[1:1<<j:2]
            q=1<<j
            im=np.array([int(W[x])*pow(int(x),-1,q)%q for x in idx],dtype=np.int64)
            odd.append(np.bincount(im,minlength=q))
        total=np.zeros(n,dtype=np.int64)
        for j,z in enumerate(odd,1):
            seq=z[(X+j-h)%len(z)]
            total+=seq
            for i in range(j+1,h+1):
                total+=z[(X+i-h)%len(z)]
        assert np.array_equal(total+h,out[:,0])
        assert int(out[:,0].sum())*4==n*(h*h+5*h)
        assert int(out[:,1].sum())*2==n*(2+h)
        for t,row in enumerate(out):
            vals=t*X-W
            P=[int(np.count_nonzero((vals[:1<<l]%(1<<l))==0)) for l in range(1,h+1)]
            assert list(row)==[sum(P),P[-1],max(P)]
            words+=1
            if h<=7:
                # All roots at every launch and every stage of the pure word.
                t0=12*n+((t-h)%n)
                for y in (1,3,t0-1,t0-3):
                    target=y*(1<<h) if y<5 else t0+h+2-(t0+2-y)*(1<<h)
                    for i in range(h):
                        labels=np.arange(1,t0+i)
                        for k in range(i+1,h+1):labels=2*labels%(t0+k)
                        assert np.count_nonzero(labels==target)==P[h-i-1]
                        raw+=len(labels)
    print("residue checks",words,"ordinary launches counted directly",raw,flush=True)

def lap(a,b):
    if not a:return (1+b/4)**-2
    x=sqrt(a)/2
    return (cosh(x)+b/(4*x)*sinh(x))**-2

def sample(f):
    rng=np.random.default_rng(177356272)
    for h,rows in [(32,131072),(64,65536),(128,32768),(256,16384),(512,8192),(1024,4096)]:
        parts=[]
        for j in range(0,rows,512):
            if (here/"pause_replay.flag").exists():
                print("paused");return
            blocks=rng.bit_generator.random_raw((512,(h+63)//64))
            got=batch(f,blocks,h)
            if not j:
                level=sum(int(u)<<(64*i) for i,u in enumerate(blocks[0]))
                active=[0]
                total=0
                peak=1
                for i in range(h):
                    active=[w//2 for x in active for w in (x,x+level-i) if not w&1]
                    total+=len(active)
                    peak=max(peak,len(active))
                assert list(got[0])==[total,len(active),peak]
            parts.append(got)
        data=np.vstack(parts)
        a=data[:,0]/(h*h);b=data[:,1]/h
        print("depth",h,"draws",rows,"means",round(a.mean(),6),round(b.mean(),6),"expected",round(.25+1.25/h,6),round(.5+1/h,6),flush=True)
        for x,y in ((1,0),(4,0),(16,0),(4,2),(0,3)):
            z=np.exp(-x*a-y*b)
            print(x,y,"sample",round(z.mean(),7),"se",round(z.std()/sqrt(rows),7),"limit",round(lap(x,y),7))
        print("freq area below 0.05",float(np.mean(a<.05)),flush=True)

if __name__=="__main__":
    with compile_local("contact_area",("-march=native",)) as lib:
        f=lib.area
        f.argtypes=[I,I,I,PTR,PTR,PTR]
        f.restype=ct.c_int
        allsmall(f)
        sample(f)
