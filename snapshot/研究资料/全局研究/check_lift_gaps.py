"""Lift classes, alternative prefixes, and two different averages."""
import ctypes as ct
import sys
from fractions import Fraction as Fr
from random import Random
from route import compile_local
from check_gap_condition import weights

W=ct.c_uint64
P=ct.POINTER(W)
I=ct.c_int

def exact(lib):
    b=lib.branch
    b.argtypes=W,W,I,I,P,P
    b.restype=I
    cases=0
    pairs=last=0
    for g in range(1,5):
        for h in range(1,11-g):
            q=h+g
            m=1<<q
            n=1<<h
            w=weights(q)
            total=0
            marked=0
            D=Fr(0)
            for t in range(m):
                s=t+h
                vals=[(s*u-w[u])%m for u in range(m)]
                pres=set(vals)
                # Count the arbitrary-target disappearance law directly.
                hist=[0]*n
                for u in range(n):
                    hist[vals[u]%n]+=1
                holes=[v for v in range(m) if hist[v%n] and v not in pres]
                total+=len(holes)
                marked+=sum(hist[v%n] for v in holes)
                for x in range(n):
                    a=W(0)
                    mass=W(0)
                    assert b(t,x,h,g,ct.byref(mass),ct.byref(a))==0
                    yset=sum(1<<y for y in range(1<<g) if (vals[x]+n*y)%m not in pres)
                    assert a.value==yset
                    cases+=1
                    if yset:
                        assert mass.value==hist[vals[x]%n]
                        if h>=2:assert mass.value%2==0
                        D+=Fr(yset.bit_count(),mass.value)
                        pairs+=yset.bit_count()
            assert D==total
            assert marked==pairs-last
            last=pairs
            if h==10-g:
                print("exact h,g, scaled U, scaled D",h,g,
                      round(q*q*marked/(m*m),7),round(h*q*total/(m*m),7),flush=True)
    print("full T,x tests and nonempty lift pairs",cases,pairs)

def random_crosscheck(lib):
    rng=Random(17735626)
    for i in range(1000):
        h=rng.randrange(1,55)
        g=rng.randrange(1,6)
        q=g+h
        m=1<<q
        x=rng.randrange(1<<h)
        t=rng.randrange(m)
        s=t+h
        a=W(0)
        mass=W(0)
        assert lib.branch(t,x,h,g,ct.byref(mass),ct.byref(a))==0
        # Build all residues after imposing each next congruence directly.
        u=[0]
        for j in range(h):
            u=[(v+(s-j)*(e-(x>>j&1)))//2 for v in u for e in (0,1)
               if not (v+(s-j)*(e-(x>>j&1)))%2]
        pres={v%(1<<g) for v in u}
        for j in range(g):
            pres|={(v+((t-j)<<j))%(1<<g) for v in pres}
        assert a.value==sum(1<<v for v in range(1<<g) if v not in pres)
        if a.value:assert mass.value==len(u)
    print("separate random checks",i+1)

def samples(lib,h,g,count):
    f=lib.sample
    f.argtypes=I,I,W,W,P,ct.POINTER(ct.c_double),P,P
    f.restype=I
    n=1<<g
    a=(W*((h+1)*n))()
    d=(ct.c_double*(h+1))()
    r=(W*(h+1))()
    top=(W*(h+1))()
    assert f(h,g,count,177356+g,a,d,r,top)==0
    print("monte carlo g,count",g,count,flush=True)
    print("h, missing pairs, (h+g)^2 U, h(h+g)D, last change after h/2, largest group")
    for j in (8,12,16,24,32,48,64,96,128,h):
        if j>h:continue
        k=sum(a[j*n:(j+1)*n])
        u=k/(count*n)
        print(j,k,round((j+g)**2*u,6),round(j*(j+g)*d[j]/(count*n),6),
              round(r[j]/max(1,k),6),top[j],flush=True)

if __name__=="__main__":
    with compile_local("lift_gaps",("-march=native",)) as lib:
        exact(lib)
        random_crosscheck(lib)
        for g in (1,2,4):
            samples(lib,192,g,1<<(int(sys.argv[1]) if len(sys.argv)>1 else 19))
