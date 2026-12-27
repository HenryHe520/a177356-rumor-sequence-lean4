"""Exact integer checks for the one-sided curvature limits.
All anchors use denominator 2^H. The final word has more digits than H.
"""
from collections import Counter
from fractions import Fraction as F
from random import Random

def chain(t, d, p, side=True, m=0):
    """d times input, d power of two. Return word, all residuals and threshold gaps."""
    w = 0
    rs = [t]
    aa = [None]
    for q in range(m+1,p+1):
        a = (q+1)*d-2*t
        b = a < 0 or (side and a == 0)
        w = 2*w+b
        t = 2*t-q*d*b
        assert 0<t<(q+2)*d
        rs.append(t)
        aa.append(a)
    return w,rs,aa

def first(w, v, p):
    return p+1-(w^v).bit_length()

def factorial_check(q, rs, d, a):
    j=q-3
    # Enclose the true E_j by starting 5 steps ahead with [-1,1].
    lo, hi = F(-1),F(1)
    for i in range(j+4,j-1,-1):
        c = 2*(rs[i+3]//d)-i-5
        D = (i+1)*(i+4)
        lo,hi = (c-(i+3)*hi)/D,(c-(i+3)*lo)/D
    assert (j+1)*(j+4)*lo > j+4-2*(a+1)
    assert (j+1)*(j+4)*hi < j+4-2*a

def experiment(h):
    rng=Random(177356+h)
    A=4
    J=h.bit_length()-1-2-3
    p=h+J
    H=h+7
    d=1<<H
    P=p+40
    stats=Counter()
    examples=[b<<(H-5) for b in range(1,64)]
    examples += [rng.randrange(1,1<<33)<<(H-32) for _ in range(25)]
    # Make an exact near hit at every offset allowed by (4).
    for q in range(h-2,p+1):
        for a in range(1,min(16, A*(1<<(q+2-h))//4)+1):
            if (q+1-a)%2==0:
                examples.append((q+1-a)<<(H-q))
    for y in examples:
        w,r,aa=chain(y,d,P)
        wl,_,_=chain(y,d,P,False)
        wr,_,_=chain(2*d-y,d,P)
        assert wr+wl==(1<<P)-1
        if wl!=w:
            stats["anchor_atomic"]+=1
            f=first(w,wl,P)
            a=chain(1,1,P,m=f)[0]
            assert w-wl==2*a+1
            assert aa[f]==0
        hits=[q for q in range(1,p+1) if 0<aa[q]<=A*(1<<(H+q-h))]
        assert len(hits)<=1
        jump=0
        steps=[0,3,127,128,247,378,512]
        if hits:
            q=hits[0]
            a=aa[q]//d
            assert a*d==aa[q]
            stats["split"]+=1
            stats["death"]+=(a==1)
            assert (a==1)==(r[q]==q*d)
            assert r[q]==(q+1-a)*d
            factorial_check(q,r,d,a)
            z=aa[q]>>q
            steps.extend([z-1,z])
            w1=chain(y+z,d,P)[0]
            w2=chain(y+z,d,P,False)[0]
            assert first(w1,w2,P)==q
            jump=w1-w2
            assert jump==2*chain(1,1,P,m=q)[0]+1
        for i in sorted(set(steps)):
            s=chain(y+i,d,P)[0]
            a=first(w,s,P)
            assert a==(q if hits and i>=z else max(p+1,a))
            if wl!=w:
                t=chain(y-i,d,P,False)[0]
                if min(first(w,s,P), first(wl,t,P))>=f:
                    assert s-w==wl-t
                    stats["symmetric"]+=1
                else:
                    stats["outside_first_tie_cell"]+=1
            # p * (Delta X - jump contribution) - Delta y
            # by (1), <= 4*2^-p, plus at most 4*p*2^-P.
            diff=s-w-(jump if a<=p else 0)
            assert abs(p*diff-(i<<(P-H))) <= (4<<(P-p))+4*p
            stats["samples"]+=1
        stats["anchors"]+=1
    print("h",h,"J",J,"totals",dict(stats))

if __name__=="__main__":
    for h in (128,256,511,1024,2048):
        experiment(h)
