"""Find the first real entries after an eligible prefix by reversing legal steps."""
from check_window_law import U,ct,compile_local


def sources(t,h,r):
    cur=[r]
    for m in range(t+h,t,-1):
        # Positive predecessor. Strict inequality except at the initial layer.
        old=[]
        for v in cur:
            for a in (v,v+m):
                if a%2: continue
                z=a//2
                if 0<z<m-1 or (m==t+1 and z==t):
                    old.append(z)
        cur=old
        if not cur: break
    assert len(set(cur))==len(cur)
    return cur


def first(t,start,bound=10000):
    for h in range(start,bound+1):
        ends=[sources(t,h,r) for r in range(3)]
        if any(ends):
            for r,states in enumerate(ends):
                for y in states:
                    z=y
                    for i in range(1,h+1):
                        z=(2*z)%(t+i)
                        assert i==h or z>0
                    assert z==r
            return h,ends
    raise ArithmeticError("requested limit reached")


def replay(t,h):
    with compile_local("check_gap_orbit") as lib:
        lib.replay_gap.argtypes=[U,U,ct.POINTER(U)]
        ret=(U*(3*(h+1)))()
        assert lib.replay_gap(t,h,ret)==0
        for i in range(1,h+1):
            arr=list(ret[3*i:3*i+3])
            assert arr==[len(sources(t,i,r)) for r in range(3)]
            if any(arr): print(t,i,arr)
        print("all initial states checked",t,"through step",h,flush=True)


if __name__=='__main__':
    for t,start in ((47452463,2),(56514861,5),(56514855,9),(56514843,13),(56514830,26)):
        h,ends=first(t,start)
        print("t,start,next,counts,one source per hit value",t,start,h,
              list(map(len,ends)),[min(e,default=0) for e in ends],flush=True)
        if t==47452463:
            assert h>=71
            replay(t,h)
