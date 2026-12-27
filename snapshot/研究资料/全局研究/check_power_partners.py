import ctypes as ct
from fractions import Fraction
from collections import Counter
from route import compile_local
import sys

def table(h):
    w=[0]
    for j in range(h):
        w+= [a+(j<<j) for a in w]
    return w

def gaps(H):
    u=ct.c_uint32
    with compile_local("carry_gap",("-march=native",)) as lib:
        lib.carry_gap.argtypes=[u]+3*[ct.POINTER(u)]
        lib.carry_gap.restype=None
        a,b=[(u*(H//32+12))() for _ in range(2)]
        parity=(u*(H+1))()
        lib.carry_gap(H,a,b,parity)
    C={0}
    for n in range(1,min(H,1024)+1):
        assert parity[n]==any(x%2 for x in C)
        if n<=16:
            w=table(n)
            assert C=={(x+v)>>n for x,v in enumerate(w) if (x+v)%(1<<n)==0}
        C={(x+j)//2 for x in C for j in [0,n+1] if (x+j)%2==0}
    res=[n for n in range(1,H+1,2) if not parity[n]]
    print("odd positions without odd carry through",H,res,flush=True)
    return res

def exact(n):
    w=table(n+1)
    V={(x+t-1)%len(w) for x,t in enumerate(w)}
    assert 0 in V
    candidates={Fraction(w[x],x) for x in range(1,len(w)) if n-1<Fraction(w[x],x)<n}
    forced=[]
    for s in sorted(candidates):
        a,b=s.numerator,s.denominator
        vals=[a*x-b*t for x,t in enumerate(w)]
        freq=Counter(vals)
        m=min(freq[vals[v]] for v in V)
        if m>=2:forced.append((str(s),m))
    print("n, admissible, candidates, forced",n,len(V),len(candidates),forced)
    return forced

def modular(h,k):
    w=table(h)
    V={(x+t-1)%len(w) for x,t in enumerate(w)}
    vals=[(k*x-t)%len(w) for x,t in enumerate(w)]
    freq=Counter(vals)
    full=min(freq.values())
    cond=min(freq[vals[v]] for v in V)
    print("h, k mod 2^h, min unrestricted, min conditioned",h,k%len(w),full,cond)
    return full,cond

if __name__=="__main__":
    H=int(sys.argv[1]) if len(sys.argv)>1 else 262144
    bad=gaps(H)
    assert bad==[1,3,9]
    assert [exact(n) for n in bad]==[[('2/3',2)],[('8/3',3)],[]]
    for h,k,lo,cond in [(3,6,2,4),(5,24,2,6),(11,1368,4,12)]:
        assert modular(h,k)==(lo,cond)
    print("passed")
