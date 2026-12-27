"""Integer tests for single gaps. Check right-hand curvature from its defining word."""
from collections import Counter

def gaps(h,z,J,left):
    q0=None
    r=z
    for q in range(h,h+J+1):
        a=q+1-2*r
        b=a<0 or (a==0 and not left)
        r=2*r-q*b
        w=-a if left else a-1
        if 0<=w<(1<<(q-h)):
            assert q0 is None
            q0=(q,w)
    if q0 is None: return 0,0,-1
    q,w=q0
    return w<<(h+J-q),(w+1)<<(h+J-q),q

def observed(h,z,J,left):
    # T=(2s+1)/2^(J+1). Scale r_{h-1} using a denominator 2^(J+2).
    d=1<<(J+2)
    ans=[]
    for s in range(1<<J):
        r=z*d+(-1 if left else 1)*(2*s+1)
        for q in range(h,h+J+1):
            a=(q+1)*d-2*r
            if 0<a<=d:
                ans.append((s,q))
                break
            r=2*r-q*d*(a<=0)
    return ans

def tail(h,z,L,t):
    # scaled starting r_{h-1} = 2z+t.
    v=2*z+t
    w=0
    for q in range(h,h+L):
        v*=2
        b=v>=2*(q+1)
        w=2*w+b
        v-=2*q*b
    return w

def test(h):
    J=h.bit_length()-1-5
    D=1<<J
    ctr=Counter()
    L=J+36
    err=0
    for z in range(h):
        for left in (False,True):
            if z==0 and left:
                continue
            a,b,q=gaps(h,z,J,left)
            hit=observed(h,z,J,left)
            assert hit==[(s,q) for s in range(a,b)]
            ctr[("L" if left else "R")+("0" if a==0 and b>0 else "+" if a<b else "-")]+=1
            if left: continue
            d=tail(h,z,L,1)-tail(h,z,L,0)
            d0=2*h*d*D-(D+2*(b-a))*(1<<L)
            err=max(err,abs(d0))
            # Uniform explicit bound using the two pieces and the anchor jump.
            assert abs(d0)*h <= (D<<L)*(16*(1+h.bit_length())+512)
    print(h,J,dict(sorted(ctr.items())), "max_abs_error",round(err/(D<<L),9))

if __name__=="__main__":
    for h in (128,255,256,511,512,1024,2026,2048,4096):
        test(h)
