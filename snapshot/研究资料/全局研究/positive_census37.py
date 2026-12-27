"""Calculate certified odd starts along the specific center-free path."""
import ctypes as ct
from route import compile_local,here
from time import monotonic
from random import Random
U=ct.c_uint64
B=ct.c_uint8
t0=126701535212
r0=59832297555
T=137438953452
C=212089391806
vC=172047277304

def fill(f,h):
    tab=(B*(1<<(2*h)))()
    assert f(h,tab)==1
    return tab

def check(f,g):
    rng=Random(194)
    sets=rows=0
    for h in (2,4,6,8,10,12):
        M=1<<h
        tab=fill(f,h)
        for trial in range(160):
            s=2*rng.randrange(2*M,200*M)
            v=rng.randrange(1,s+1)
            last=s+2*h+30
            got=(U*259)()
            r=g(s,v,last,h,s,last,tab,got)
            out=[0]*259
            z=v
            for i in range(s,last+1):
                if i!=s:
                    z=(2*z-1)%i+1
                if z*2==i+2:
                    z=0
                    break
                if i==s or i%2:continue
                out[257]+=(z==2);out[258]+=(z==i)
                if i<s+h:continue
                if min(z,i+2-z)<=M:out[256]+=1
                else:
                    a={z}
                    for j in range(i,i-h,-1):
                        a={(x+b*j)//2 for x in a for b in (0,1) if (x+b*j)%2==0 and x not in (1,j+1)}
                    out[sum(x%2 for x in a)]+=1
                    rows+=1
            assert z==r
            if r:assert out==list(got)
            sets+=1
    print('scalar intervals, explicit backward rows',sets,rows,flush=True)

def run(f,g):
    h=12
    tab=fill(f,h)
    m=t0;v=r0
    cnt=(U*259)()
    start=monotonic()
    for goal in (t0+(1<<32)+h,t0+(1<<33)+h,T+h,C):
        while m<goal:
            if (here/'pause_replay.flag').exists():
                print("stopped",flush=True)
                return
            end=min(goal,m+(1<<27))
            v=g(m,v,end,h,t0,T,tab,cnt)
            assert 0<v<=end
            m=end
        print('checkpoint',m,v,'marks',list(cnt)[257:],'seconds',round(monotonic()-start,2),flush=True)
        if goal<=T+h:
            last=goal-h
            odd=(last-t0)//2
            assert sum(cnt[:257])==odd+1
            ev=sum(cnt[1:256])
            print("D",t0,last,"odd",odd,"even",ev,"near",cnt[256],"certified",odd+ev,
                  "classes",odd+sum(i*n for i,n in enumerate(cnt[:256])),flush=True)
            print("count histogram",[(i,n) for i,n in enumerate(cnt[:256]) if n],flush=True)
    assert v==vC
    print("verified",m-t0,"steps",flush=True)

if __name__=='__main__':
    with compile_local('positive_census37',('-march=native',)) as lib:
        f=lib.fill_odd
        f.argtypes=[U,ct.POINTER(B)]
        f.restype=ct.c_int
        g=lib.advance_positive
        g.argtypes=[U,U,U,U,U,U,ct.POINTER(B),ct.POINTER(U)]
        g.restype=U
        check(f,g)
        run(f,g)
