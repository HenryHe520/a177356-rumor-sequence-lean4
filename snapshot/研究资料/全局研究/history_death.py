"""Last positive P just before extinction in the formal history tree."""
from history_sample import I,ptr,compile_local,ct,np
import sys

def reference(s,r,h):
    values=[r]
    for j in range(h):
        w=[(x+b*(s-j))//2 for x in values for b in [0,1] if (x+b*(s-j))%2==0]
        if not w:return j,len(values)
        values=w
    return h,0

def sample(lib,a,b,h):
    cap=8*h+512
    while True:
        ans=np.zeros((len(a),2),np.uint32)
        work=np.empty((2*cap,(h+63)//64),np.uint64)
        r=lib.last_positive(len(a),h,cap,a.ctypes.data,b.ctypes.data,work.ctypes.data,ans.ctypes.data)
        if r==0:return ans
        if r!=-1:raise RuntimeError(r)
        cap*=2
        assert cap<=1<<20

def simulate(trials,h):
    import math
    seed=87415261
    rng=np.random.default_rng(seed)
    counts=np.zeros((h+1,4),dtype=float)
    top=np.zeros(h+1,dtype=int)
    with compile_local("history_death") as lib:
        lib.last_positive.argtypes=[I,I,I,ptr,ptr,ptr,ptr]
        lib.last_positive.restype=ct.c_int
        checked=0
        for d in (1,4,17,63,64,65,128,141,h):
            size=500,(d+63)//64
            a,b=rng.bit_generator.random_raw(size),rng.bit_generator.random_raw(size)
            x=sample(lib,a,b,d)
            for s,r,y in zip(a,b,x):
                assert reference(int.from_bytes(s.tobytes(),'little'),int.from_bytes(r.tobytes(),'little'),d)==tuple(y)
                checked+=1
        print("integer tests",checked,"seed",seed,"trials",trials,"depth",h,flush=True)
        for start in range(0,trials,25000):
            size=min(25000,trials-start),(h+63)//64
            a,b=rng.bit_generator.random_raw(size),rng.bit_generator.random_raw(size)
            x=sample(lib,a,b,h)
            for i in range(4):
                counts[:,i]+=np.bincount(x[:,0],weights=x[:,1].astype(float)**i,minlength=h+1)
            np.maximum.at(top,x[:,0],x[:,1])
    print("unfinished paths",int(counts[h,0]))
    print("interval events last_mean last_second last_third max last_mass mass_se cumulative")
    for d in [0]+[1<<i for i in range(h.bit_length()-1)]:
        e=max(1,2*d)
        cnt,m1,m2,m3=counts[d:e].sum(axis=0)
        print((d,e),int(cnt),*(round(u,6) for u in (m1/cnt,m2/cnt,m3/cnt)),
              top[d:e].max(),"%.7f %.7f %.7f"%(m1/trials,math.sqrt((m2-m1*m1/trials))/trials,counts[:e,1].sum()/trials))
if __name__=="__main__":
    simulate(int(sys.argv[1]) if len(sys.argv)>1 else 1000000,512)
