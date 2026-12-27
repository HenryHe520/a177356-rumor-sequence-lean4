"""Lossless sieve for two successive U,V,Z contacts. Only integer arithmetic."""
import sys
from collections import Counter
from math import isqrt
from random import Random
from check_contact_graph import build, names, slow
from route import compile_local


def val(x):
    return (x & -x).bit_length()-1


def W(x):
    return sum((1 << i)*i for i in range(x.bit_length()) if x >> i & 1)


def direct(s,cap):
    cap-=cap%2
    v=slow(s//2,s+cap)
    if v==0: return
    m=v//4*2
    v2=slow(m//2,m+cap)
    if v2:
        return (s,m,2*(v2//4),names[v%4]+names[v2%4])


def sieve(n,H,stats):
    """Return all double contacts on [N,2N), N=2^n, length <=H per edge."""
    assert n>=9 and n<=H<=3*n
    N=1 << n
    P=2 << H
    seen=set()
    for d in range(n-(n%2),H+1,2):
        # Necessary d>=n-1 and d even. At h=H, d<=H.
        for D in range(1,(P*(d+5))//(N*N)+1):
            b=D.bit_length()
            E=1 << b
            # X1 aligned to a multiple of E? If so large contribution comes
            # from X1. Possible J: Z gives 2^(H-d+1), U gives the same; V 0.
            if H-d>=b:
                choices=(0,2 << (H-d))
            else:
                # X_i<=P/N, so J<=2P/N.
                choices=[0]+[1 << j for j in range(b,H+3-n)]
            stats["D values"]+=1
            for J in choices:
                stats["quadratics"]+=1
                # Exact roots enclose s. For L=s+d+n+eta the two bounds use
                # eta=5 with J-2E (lower), and eta=-1 with J+2E (upper).
                C=(H-b+2)*D-J
                lhs=C+2*E
                rhs=d+n+5
                low=(isqrt((lhs-D*rhs)**2+4*D*d*P)-lhs-D*rhs)//(2*D)
                if low>=2*N: continue
                lhs=C-2*E
                rhs=d+n-1
                high=(isqrt((lhs-D*rhs)**2+4*D*d*P)-lhs-D*rhs)//(2*D)
                if high<N: continue
                assert high-low<=16
                # For s in this interval (and the octave), X1 lies here:
                low=max(low,N)
                high=min(high,2*N-1)
                if low>high:continue
                A=(P-1)//(high+n+5)+1
                B=P//(low+n-1)
                u=1 << (H-d)
                A=(A+u-1)//u*u
                if A>B: continue
                # A multiple of J/2 must occur between X1-D and X1.
                if J and (A-D-1)//(J//2)==B//(J//2): continue
                stats["ranges"]+=1
                for x in range(A,B+1,u):
                    # x=X1. Check (6) directly and recover s.
                    t=val(x)
                    if t==H-d:rs=(0,2)
                    elif t==H-d+1:rs=(1,)
                    else:continue
                    if x<=D:continue
                    stats["W computed"]+=1
                    W1=W(x)
                    for r in rs:
                        num=P+W1-(r << t)
                        if num%x: continue
                        s=num//x-H
                        if not low<=s<=high or s%2:continue
                        y=x-D
                        t2=val(y)
                        r2=P+W(y)-(s+d+H)*y
                        if r2 not in (0,1 << t2,2 << t2):continue
                        if H-t2+(r2==1 << t2)>H:continue
                        stats["formal"]+=1
                        rec=direct(s,H)
                        if rec: seen.add(rec)
    return sorted(seen)

def from_graph(e,n,H):
    out=[]
    for s in range(1 << (n-1),1 << n):
        j=e[s]//4
        if not j or 2*(j-s)>H: continue
        k=e[j]//4
        if k and 2*(k-j)<=H:
            out.append((s*2,j*2,k*2,names[e[s]%4]+names[e[j]%4]))
    return out


def test_jumps():
    rng=Random(177356)
    for _ in range(20000):
        y=rng.getrandbits(80)+1
        D=rng.getrandbits(20)+1
        x=y+D
        b=D.bit_length()+rng.randrange(0,8)
        E=1 << b
        r1,r2=rng.randrange(3),rng.randrange(3)
        g1=W(x)-(r1 << val(x))
        g2=W(y)-(r2 << val(y))
        z=x//E*E
        c=0 if z<y else (r2 if z==y else (2-r1 if z==x else 2))
        J=c << val(z) if c else 0
        assert abs(g1-g2-(b-2)*D-J)<2*E
    print("checked 20,000 jumps at arbitrary heights")


def check_once():
    with compile_local("even_contact_graph") as lib:
        edge,p,w=build(lib,2**18+256)
    stats=Counter()
    cases=0
    hits=0
    unique=set()
    for n in range(9,18):
        for H in sorted({2*n-4,2*n,2*n+6}):
            a=sieve(n,H,stats)
            r=from_graph(edge,n,H)
            assert a==r,(n,H,a,r)
            cases+=1
            hits+=len(a)
            unique.update(a)
    print("exact graph comparisons:",cases,"matches counted with repeats:",hits)
    print("graph examples:",sorted(unique))
    print(dict(stats),flush=True)


def large(a,b,offset):
    stats=Counter()
    active=[]
    for n in range(a,b+1):
        H=2*n-(n.bit_length()-1)+offset
        H-=H%2
        out=sieve(n,H,stats)
        if out: active.append((n,H,out))
        if n%128==0: print("through",n,"quadratics",stats["quadratics"],flush=True)
    print("range",a,b,"offset",offset,"nonempty",active)
    print(dict(stats),flush=True)


if __name__=='__main__':
    if '--check' in sys.argv:
        test_jumps()
        check_once()
        sys.argv.remove('--check')
    for i in range(1,len(sys.argv),3):
        large(*map(int,sys.argv[i:i+3]))
