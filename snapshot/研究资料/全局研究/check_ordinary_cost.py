"""Minimum occupation and multiplicity costs along all two-bit transitions."""
from route import compile_local,here
import ctypes as ct
from time import monotonic
import argparse
I=ct.c_uint32

def slow(h):
    N=1<<h; inf=10**8
    a=[[0]*7 for _ in range(N)]
    for e in range(2,2*N+1,2):
        b=[[inf]*7 for _ in range(N)]
        for v,old in enumerate(a):
            u=2*v
            for x in (2*u,2*u-e+1):
                for r in (2*x,2*x-e):
                    row=b[r//2%N]
                    for j in range(7):row[j]=min(row[j],old[j])
        for i,row in enumerate(b):
            if row[0]==inf:continue
            pts={2*i+8*N}
            E=e+16*N
            for j in range(h):
                t=E-j
                pts={(p+t*z)//2 for p in pts for z in (0,1) if not (p+t*z)%2}
                if j==h-2:
                    v=sum(x&1 for x in pts)
                    c0=len(pts)
            u=sum(x&1 for x in pts)
            costs=(u>0,(u>0)+(v>0),len(pts)+c0,u,u>=2,u>=4,u+v)
            for j,z in enumerate(costs):row[j]+=z
        a=b
    return list(map(min,zip(*a)))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--height',type=int,default=14)
    parser.add_argument('--modes',default='0123456')
    args=parser.parse_args()
    with compile_local('ordinary_cost',('-march=native',)) as lib:
        f=lib.ordinary_min
        f.argtypes=[I,I]+[ct.POINTER(I)]*5
        f.restype=I
        for h in range(4,args.height+1,2):
            M=1<<h
            buf=[(I*M)() for j in range(5)]
            t0=monotonic()
            ref=slow(h) if h<=8 else None
            for j in map(int,args.modes):
                if (here/'pause_replay.flag').exists():raise SystemExit
                v=f(h,j,*buf)
                if ref:assert v==ref[j],(v,ref)
                den=M if j in (0,3,4,5) else 2*M
                print('depth',h,'mode',j,v,den,v/den,'seconds',round(monotonic()-t0,2),flush=True)
