"""Integer filter for all possible first differences within a moving band."""
from check_signed_prefix import candidates, upper_values
def visible(h,w):
    assert h>=32 and 1<=w<=2*h
    L=(h+w-(2*w+3).bit_length())*(2*w)
    U=(h+w-(2*w).bit_length()+8)*(2*w+4)
    return (1<<L.bit_length())<U

def intervals(seq):
    t=[]
    for v in seq:
        if t and t[-1][1]+1==v:t[-1]=(t[-1][0],v)
        else:t.append((v,v))
    return t

def run():
    comparisons=extra=0
    for h in range(32,101):
        c=h-2*(h-1).bit_length()-8
        for w in range(1,2*h+1):
            if not visible(h,w):
                # Check the exact y interval against the two analytic endpoints.
                N=1<<h
                M=1<<c
                assert 2*w*M < (2*w+4)*M < N//2
                assert ((2*w)*N*M)//(N+w)+1==2*w*M
                assert ((2*w+4)*N*M-1)//(N+w)==(2*w+4)*M-1
                assert set(upper_values(h,w-h,0))=={-N+w+2,2*w+2}
                s=h+w+c
                for q in (N-w-2,2*w+2):
                    lo=(q-2)*N*M//(N+w)+1
                    hi=((q+2)*N*M-1)//(N+w)
                    if q>N//2:lo,hi=N*M-hi,N*M-lo
                    assert (lo,hi)==(2*w*M,(2*w+4)*M-1)
                    assert (s+8)*hi<N
                    lower=(s-hi.bit_length())*lo
                    upper=(s-lo.bit_length()+8)*hi
                    assert 1<<lower.bit_length()>=upper
                if candidates(h,w-h,0,True,c):extra+=1
                comparisons+=1
    print("comparison cuts",comparisons,"extra beyond rounded filter",extra,flush=True)
    for h in (64,100,256,777,1000,1536,1777,4096,9999,100000,1000000):
        spots=[w for w in range(1,2*h+1) if visible(h,w)]
        central=[w-h for w in spots if 2*abs(w-h)<=h]
        gaps=intervals(central)
        boundaries=[(-h//2-1,-(h//2)-1)]+gaps+[(h//2+1,h//2+1)]
        longest=max((c-b-1,b+1,c-1) for (a,b),(c,d) in zip(boundaries,boundaries[1:]))
        print("H",h,"steps",3*h-2*(h-1).bit_length()-8,
              "remain",len(spots),"central",len(central),gaps,"clear",longest,flush=True)

if __name__=='__main__':
    run()
