from route import compile_local,here
from math import log2
import ctypes as ct
class Test:
    def __init__(self,lib,top):
        self.data=(ct.c_uint64*(2<<(2*top)))()
        self.val=(ct.c_uint64*20)()
        self.f=lib.lift_bound
        self.f.restype=ct.c_int
        self.f.argtypes=[ct.c_uint32]*4+[ct.POINTER(ct.c_uint64)]*2
    def test(self,h,x,y,n=80):
        assert 2<=h<=12 and h%2==0 and n%5==0 and n<=100
        i=self.f(h,x%(1<<h),y%(1<<h),n,self.data,self.val)
        return i,self.val[(i if i else n)//5-1]

class Weights:
    def __init__(self,lib,top):
        self.t=(ct.c_uint32*(1<<(3*top)))()
        self.build=lib.transfer_build
        self.build.argtypes=[ct.c_uint32]*3+[ct.POINTER(ct.c_uint32)]
        self.build.restype=None
        self.step=lib.transfer_weight
        self.step.argtypes=[ct.c_uint32,ct.POINTER(ct.c_uint32),ct.POINTER(ct.c_uint64),ct.POINTER(ct.c_uint64)]
        self.step.restype=None
    def calc(self,h,a,b,steps=18):
        self.build(h,a,b,self.t)
        n=1<<h
        w=[1]*n
        out=(ct.c_uint64*n)()
        rates=[]
        for j in range(steps):
            self.step(h,self.t,(ct.c_uint64*(n+1))(0,*w),out)
            upper=max(log2(y/x)/h for x,y in zip(w,out))
            lower=min(log2(y/x)/h for x,y in zip(w,out))
            rates.append((lower,upper))
            if all(y**5 <= (x**5 << (3*h)) for x,y in zip(w,out)):
                return j,upper,w
            if all(y**5 >= (x**5 << (3*h)) for x,y in zip(w,out)):break
            r=max(0,max(out).bit_length()-48)
            w=[max(1,x>>r) for x in out]
        return -1,min(v for u,v in rates),None

from math import gcd
from check_delay_pair import trial,ord2
def boxes(T):
    seen=set()
    for a in range(1,T//2+1):
        for x,y,z,w in [(1,1,1027,1021),(1169,879,1171,877),(1535,513,769,255),(1637,411,205,51)]:
            for b in range((x*a+y-1)//y,min(z*a//w,T-a)+1):
                if gcd(a,b)==1:
                    assert (a,b) not in seen
                    seen.add((a,b))
                    yield a,b
def norm(x,y):
    if x%2==0:x,y=y,x
    d=ord2(y)
    if d%2:return
    y>>=d
    if ((1+d)*y-x)%4:y=-y
    if (x,y,d)==(1,1,0):return
    if not trial(x,y,d)[0]==trial(y,x,-d)[0]==2:return
    assert (y-x)%2==0
    return x,y,d
def both(a,b,h):
    t=norm(a,b)
    if not t:return None
    x,y,d=t
    def row(x,y,d):
        n=1<<h
        # D0=(M-1)/B=((y-x)/2x,-(d*y+y-x)/4x)
        f=pow(x,-1,n)
        return ((y-x)//2*f%n,-((d+1)*y-x)//4*f%n)
    return row(x,y,d),row(y,x,-d)

from functools import lru_cache
from itertools import product
from random import Random

def direct_lifts(h,dx,dy,m):
    n=1<<h
    f=[[1]*n for _ in range(n)]
    for i in range(1,m+1):
        g=[[0]*n for _ in range(n)]
        for x,y in product(range(n),repeat=2):
            for k in range(4):
                a=(2*x+k)%n
                b=(2*y+x)%n
                # k is 0,1,-1; for -1 use a separate address
                if k==2:continue
                if k==3:a=(2*x-1)%n
                val=(f[x][y] if k!=3 else 0)+(f[(x+dx)%n][(y+dy)%n] if k!=1 else 0)
                g[a][b]=max(g[a][b],val)
        f=g
        if i%5==0:
            v=max(map(max,f))
            if v<1<<(3*i//5):return i,v
    return 0,v

def br(t):
    return (sum(x<<i for i,x in enumerate(t)),
            sum(t[i]*i*(1<<(i-1)) for i in range(1,len(t))))
def direct_transfer(h,a,b,w):
    n=1<<h
    tab={}
    for bits in product(range(2),repeat=h):
        x,y=br(bits)
        mask=sum(v<<i for i,v in enumerate(bits))
        for v in product((-1,0,1),repeat=h):
            X,Y=br(v)
            c=(X-a*x)%n,(Y-b*x-a*y)%n
            k=sum((x!=0)<<i for i,x in enumerate(v))
            tab.setdefault(c,[]).append((mask,w[k]))
    return [max(sum(v for m,v in t if not m&j) for t in tab.values()) for j in range(n)]
def validate(lifts,T):
    rnd=Random(221)
    for i in range(48):
        h=2+2*(i%2)
        n=1<<h
        a,b=rnd.randrange(n),rnd.randrange(n)
        assert direct_lifts(h,a,b,20)==lifts.test(h,a,b,20)
        w=[rnd.randint(1,65536) for i in range(n)]
        T.build(h,a,b,T.t)
        v=(ct.c_uint64*n)()
        T.step(h,T.t,(ct.c_uint64*(n+1))(0,*w),v)
        assert list(v)==direct_transfer(h,a,b,w)
    print('direct lift and delayed operator comparisons',48,48,flush=True)
def masks(T):
    vals=None
    with (here/'delayed_masks.tsv').open('w',encoding='ascii') as out:
        print('h s u depth weights_if_excluded'.replace(' ','\t'),file=out)
        for h in (2,4,6):
            now=set()
            made=0
            for s in range(0,1<<(h+1),2):
                for u in range(1,1<<h,2):
                    if vals is not None and (s%(1<<(h-1)),u%(1<<(h-2))) not in vals:continue
                    code,r,w=T.calc(h,u,-s*u//2)
                    made+=1
                    if code<0:now.add((s,u))
                    print(h,s,u,code,*(w or []),sep='\t',file=out)
            vals=now
            assert all((s,(-u)%(1<<h)) in vals for s,u in vals)
            print('masks length',h,'tested',made,'remaining',len(vals),'s',sorted(set(s for s,u in vals)),flush=True)
        assert len(vals)==188 and not any(s==6 for s,u in vals)
    return vals


class Forward:
    def __init__(self,lib,top):
        self.mem=(ct.c_uint64*(2*(top+4)**2))()
        self.top=top
        self.f=lib.fw_bound
        self.f.restype=ct.c_int
        self.f.argtypes=[ct.c_uint32]*3+[ct.POINTER(ct.c_uint64)]*2
        self.bounds=(ct.c_uint64*20)()
    def test(self,a,b,n=80):
        assert a+b<=self.top and 0<n<=100 and not n%5
        i=self.f(a,b,n,self.mem,self.bounds)
        return i,self.bounds[(i if i else n)//5-1]

def forward_python(a,b,n=20):
    s=a+b
    f={(i,j):1 for i in range(s) for j in range(s)}
    for t in range(1,n+1):
        g={}
        for i,j in f:
            g[i,j]=max(sum(f.get((2*i-j+d,2*j+c-r),0) for r in (0,a,b,s)) for c,d in product((0,1),(-1,0,1)))
        f=g
        if t%5==0 and max(f.values())<=1<<(3*t//5):return t,max(f.values())
    return 0,max(f.values())

def finish(lib,vals,A):
    out=[]
    for a,b in A:
        x,y,d=norm(a,b)
        s=ord2(y-x)
        if not d and s>=6 and (s%128,((y-x)>>s)*pow(x,-1,64)%64) not in vals:continue
        out.append((a,b))
    print('after length-six weights',len(out),'first',sorted(out,key=sum)[:12],flush=True)
    fw=Forward(lib,3600)
    for a in range(1,7):
        for b in range(a,9):
            assert forward_python(a,b)==fw.test(a,b,20)
    print('forward integer checks',sum(9-a for a in range(1,7)))
    specs={(204,205):3,(236,709):3,(372,1117):2,(409,1229):1,
           (819,820):2,(439,1316):2,(447,1345):1,(769,1023):1,
           (895,897):1,(773,1029):1,(371,1489):1,(1021,1025):1}
    for (a,b),d in specs.items():
        assert (a,b) in out
        i,v=fw.test(a*d,b*d)
        assert i
        print('forward',a,b,'factor',d,'depth',i,'max',v,flush=True)
        out.remove((a,b))
    print('final',len(out),'first',sorted(out,key=sum)[:12],flush=True)
    assert sorted((a,b) for a,b in out if a+b<=2048)==[(1,3),(1,4),(3,4)]
    return out

def search(lib):
    c=Test(lib,10)
    T=Weights(lib,6)
    validate(c,T)
    vals=masks(T)
    with (here/'delayed_lift_bounds.tsv').open('w',encoding='ascii') as out:
        print('h x y first_depth max_at_depth_or_80'.replace(' ','\t'),file=out)
        @lru_cache(None)
        def test(h,x,y):
            i,v=c.test(h,x,y)
            print(h,x,y,i,v,sep='\t',file=out)
            return i==0
        old=None
        for h in (4,6,8,10):
            old=[u for u in range(1,1<<h,2) if (old is None or u%(1<<(h-2)) in old) and test(h,2*u%(1<<h),-u%(1<<h))]
            print('s=2 length',h,'allowed u',old,flush=True)
        assert old==[341,1023]
        A=list(boxes(8192))
        print('closed boxes',len(A))
        A=[(a,b) for a,b in A if norm(a,b)]
        print('align and two digits',len(A))
        for h in (4,6,8,10):
            A=[(a,b) for a,b in A if all(test(h,u,v) for u,v in both(a,b,h))]
            print('lifting',h,len(A),'first',sorted(A,key=sum)[:7],flush=True)
        print('distinct lift tables',test.cache_info().misses)
    # use the excluded adjacent closed parameter intervals too
    A=[(a,b) for a,b in A if 2048*a not in [(a+b)*d for d in (408,411,510,513,877,879,1021)]]
    print('open at excluded endpoints',len(A),'first',sorted(A,key=sum)[:10],flush=True)
    assert sorted((a,b) for a,b in A if a+b<=408)==[(1,3),(1,4),(3,4)]
    A=finish(lib,vals,A)
    with (here/'ratio_candidates8192.tsv').open('w',encoding='ascii') as out:
        print('a\tb',file=out)
        for a,b in sorted(A,key=sum):print(a,b,sep='\t',file=out)

if __name__=='__main__':
    with compile_local('delayed_lifts',('-march=native',)) as lib:search(lib)
