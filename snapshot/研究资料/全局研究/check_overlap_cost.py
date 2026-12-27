from route import compile_local
import ctypes as c
import sys, math, time
U,Q=c.c_uint,c.c_uint64
def run(lib,h,beta,restrict=0):
    assert 4<=h<=20 and 0<beta<=65535 and restrict in (0,1)
    start=time.time()
    n=2**h
    buf=(U*n)()
    z=(Q*6)(beta,0,0,0,0,restrict)
    lib.bound(h,(U*n)(),buf,(Q*(n//4))(),(Q*(n//4))(),z)
    b,s,u,v,m,r=z
    pressure=u-v-45+h-1+(m-1).bit_length()
    print("h,b,r",h,b,r,"sum min,shift(+,-),max",s,u,v,m,"logZ upper",pressure,
          "rate",round(pressure/n,8),"L .5",round((b*s+n//2-pressure)/(b*n),9),"time",round(time.time()-start,2),flush=True)
if __name__=="__main__":
    with compile_local("overlap_cost",("-march=native",)) as lib:
        for param in sys.argv[1:]:
            if __import__("pathlib").Path("pause_replay.flag").exists(): break
            run(lib,*map(int,param.split(",")))
