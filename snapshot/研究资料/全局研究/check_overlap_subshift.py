"""Integer upper bounds on the sum of 2^(-excess/d), with word restrictions."""
from route import compile_local
import ctypes as c
import sys, time
U,Q=c.c_uint,c.c_uint64

def permit(a,h,kind):
    if kind==0:return 1
    if kind==1:return int((a&7) not in (2,5))
    moves=((0,1),(2,None),(3,2),(None,0))
    S={0,1,2,3}
    for j in reversed(range(h)):
        S={moves[k][(a>>j)&1] for k in S}-{None}
    return int(bool(S))

def upper(k,d):
    e=32*d-k
    if e<=0:return 1
    l,r=0,2**32
    while r>l+1:
        m=(l+r)//2
        if m**d>=1<<e:r=m
        else:l=m
    return r

def run(lib,h,d,kind):
    assert 4<=h<=20 and 1<=d<=128 and kind in (0,1,2)
    start=time.time()
    n=2**h
    z=(Q*6)(d,0,0,0,0,kind)
    allow=(U*n)(*(permit(a,h,kind) for a in range(n)))
    assert list(allow)==list(allow)[::-1]
    weight=(Q*(n+1))(*(upper(k,d) for k in range(n+1)))
    assert all(weight[k]**d>=1<<(32*d-k) for k in range(min(n,32*d)+1))
    lib.bound(h,(U*n)(),(U*n)(),(Q*(n//4))(),(Q*(n//4))(),z,allow,weight)
    d,s,u,v,m,r=z
    pressure=u-v-45+h-1+(m-1).bit_length()
    print("h,d,lang",h,d,r,"sum min,shift(+,-),max",s,u,v,m,"logZ upper",pressure,
          "L .5",s+d*(n//2-pressure),"/",n,"=",round((s+d*(n//2-pressure))/n,9),"time",round(time.time()-start,2),flush=True)
if __name__=="__main__":
    with compile_local("overlap_subshift",("-march=native",)) as lib:
        for param in sys.argv[1:]:
            if __import__("pathlib").Path("pause_replay.flag").exists(): break
            run(lib,*map(int,param.split(",")))
