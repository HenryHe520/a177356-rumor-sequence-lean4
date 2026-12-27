"""Exact checks of the no-isolation/edge alternative. All polynomial tests use beta^5=8."""
from fractions import Fraction as F
from math import gcd
from itertools import product
from check_boundary_density import sign, zero, T
from functools import lru_cache

def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def times(x,r):
    for _ in range(r):x=T(x,0)
    return x

# Intervals on the t-axis scaled by 8.
top=(8,0,0,0,0)
right={2:top}
for r in range(2,6):
    e=tuple(int(i==5-r) for i in range(5))
    right[r+1]=sub(right[r],e)

def image(r,x):return times(sub(right[r],x),r)

def endpoint(k):
    assert sign(right[5])==1 and sign(right[6])==-1
    runs=[];x=zero
    for _ in range(k):
        r=next(j for j in range(2,6) if sign(sub(x,right[j+1]))>0)
        runs.append(r)
        x=image(r,x)
        assert sign(x)>0 and sign(sub(top,x))>0
    s=''.join(str(i%2)*r for i,r in enumerate(runs))
    # The run sequence is infinite, so this is an enclosure even at the last cut.
    a=F(int(s,2),1<<len(s));b=a+F(1,1<<len(s))
    assert a>F(1,64) and b<F(1,40)
    v=int(a*10**60);assert v==int(b*10**60)
    print("first runs",runs[:32],"bits",len(s),flush=True)
    print("c=0."+str(v).zfill(60))
    print("enclosure",a,b,flush=True)
    return tuple(runs)

@lru_cache(maxsize=None)
def extend(x,y,r):
    # Intersect with the chosen branch before applying its decreasing affine map.
    z=right[r+1] if r<5 else zero
    a=x if sign(sub(x,z))>=0 else z
    b=y if sign(sub(y,right[r]))<=0 else right[r]
    if sign(sub(b,a))<0:return ()
    return image(r,b),image(r,a)

def suffix_possible(w,cut):
    for i in range(len(w)):
        for j,r in enumerate(w[i:]):
            if r==cut[j]:continue
            if (r>cut[j])==(j%2==0):return False
            break
    return True

def checks(cut,k):
    count=0
    for l in range(1,k+1):
        ok=0
        for w in product(range(2,6),repeat=l):
            state=(zero,top)
            for r in w:
                state=extend(*state,r)
                if not state:break
            assert bool(state)==suffix_possible(w,cut)
            ok+=bool(state);count+=1
        print("runs",l,"admissible",ok,flush=True)
    print("all run words",count,flush=True)

def isolated(x,d,n):
    for i in range(n):
        if (8*x)//d in (2,5):return True
        x=2*x%d
    return False

def phases():
    aok=allfirst=pairs=0
    for b in range(3,258,2):
        p=1
        while pow(2,p,b)!=1:p+=1
        d=(1<<p)-1
        for a in range(1,b):
            if gcd(a,b)>1:continue
            allfirst+=1
            if isolated(a,b,p):continue
            aok+=1
            word=a*d//b
            W=sum((p-j)*(word&(1<<j)) for j in range(p))
            for u in range(b):
                # xi=-(u*a/b + W/d + p*a/(bd)) mod 1
                t=(-(u*a*d+W*b+p*a))%(b*d)
                assert (d*t+p*a*d)%(b*d)==0
                assert isolated(t,b*d,p*(b//gcd(b,p)))
                pairs+=1
    print("odd rational phases, first, without isolated, tested pairs",allfirst,aok,pairs,flush=True)

def companion():
    edges={(3,3,1):(3,3,0),(3,3,0):(3,2,1),(3,2,0):(4,4,0),
           (4,4,0):(4,4,1),(4,4,1):(4,5,0),(4,5,1):(3,3,1)}
    tests=[0]*3
    for m in range(2048,2304):
        for y in range(1,(m-1)//40+1):
            for b in (0,1):
                for p,k in {(p,k) for p,k,u in edges if b==u}:
                    v=m+2-y if b else y
                    w=(m*k+2*p-3*v)
                    if w%4:continue
                    w//=4
                    for j in range(3):
                        i=m+j
                        assert 3*v+4*w==i*k+2*p
                        assert 0<v<i+2 and 0<w<i+2
                        if (p,k)==((3,3) if b else (4,4)):
                            d=min(w,i+2-w)
                            assert 4*d==3*(1<<j)*y and d%3==0 and 40*d<3*i
                            tests[j]+=1
                            break
                        p,k,c=edges[p,k,b]
                        v,w=2*v-(i+1)*b,2*w-(i+1)*c
                    else:raise AssertionError
    print("integer companion by lag",*tests,"total",sum(tests))

if __name__=="__main__":
    checks(endpoint(110),9)
    phases()
    companion()
    print("OK")
