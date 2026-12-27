"""First time every seed at t has died or met a positive stream orbit."""
from route import compile_local
import ctypes as ct
import argparse
U = ct.c_uint32
W = ct.c_uint64
fields = 'n direct join active classes anchors born seed target steps width area births cross death'.split()

class Scan:
    def __init__(self, lib, max_start, max_end):
        assert 4<=max_start<=max_end<2**31-1
        self.max_start,self.max_end=max_start,max_end
        self.slot=(ct.c_int32*(max_end+1))()
        self.g=(U*(3*max_start))()
        self.a=(U*(2*(max_end+1)))()
        self.fn=lib.cover
        self.fn.argtypes=[U]*5+[ct.c_void_p]*4
        self.fn.restype=ct.c_int

    def __call__(self,t,cap,gap=2,phase=0,low=0):
        assert 4<=t<=self.max_start and t<=cap<=self.max_end and 0<=phase<gap<2**32 and 0<=low<=t
        out=(W*len(fields))()
        status=self.fn(t,cap,gap,phase,low,self.slot,self.g,self.a,out)
        v=dict(zip(fields,out))
        assert status==int(v['active']>0)==int(v['classes']>0)
        assert v['direct']+v['join']+v['active']==t
        assert v['anchors']+v['cross']+v['death']==v['births']
        return v

def simple(t,cap,gap,phase,low):
    a=set()
    g={i:1 for i in range(1,t+1)}
    direct=join=steps=width=area=births=cross=death=0
    for n in range(t,cap+1):
        if n>t:
            steps+=len(g)
            area+=len(a)
            b=[(2*x)%n for x in a]
            death+=b.count(0)
            a=set(b)-{0}
            cross+=len(b)-len(a)-b.count(0)
        if n%gap==phase:
            births+=1
            x=low or n
            cross+=int(x in a)
            a.add(x)
        width=max(width,len(a))
        f={}
        for r,h in g.items():
            y=r if n==t else (2*r)%n
            if not y: direct+=h
            elif y in a: join+=h
            else: f[y]=f.get(y,0)+h
        g=f
        if not g: break
    return dict(n=n,direct=direct,join=join,active=sum(g.values()),classes=len(g),
                anchors=len(a),steps=steps,width=width,area=area,births=births,cross=cross,death=death)

def verify(t,v,gap,phase,low):
    n=v['n']
    x=v['seed']
    assert 1<=x<=t
    if v['born']:
        s=v['born']
        assert t<=s<=n and s%gap==phase
        y=low or s
        for m in range(s+1,n+1): y=2*y%m
        assert y==v['target']>0
    for m in range(t+1,n+1):
        assert x
        x=2*x%m
    assert x==v['target']
    if not v['active']: assert bool(v['born'])==bool(x)

def check(lib):
    jobs=0
    scan=Scan(lib,259,1300)
    for t in range(4,260):
        for gap,phase,low in [(2,0,0),(1,0,0),(2,0,2),(2,1,1),(4,2,0),(7,3,3),(9,1,0),(10000,0,0)]:
            cap=t+(t%5)*t
            v=scan(t,cap,gap,phase,low)
            w=simple(t,cap,gap,phase,low)
            assert all(v[k]==w[k] for k in w),(t,gap,phase,low,v,w)
            verify(t,v,gap,phase,low)
            jobs+=1
    print('independent small-set checks',jobs)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--check',action='store_true')
    p.add_argument('--lo',type=int,default=6)
    p.add_argument('--hi',type=int,default=17)
    p.add_argument('--gap',type=int,default=2)
    p.add_argument('--phase',type=int,default=0)
    p.add_argument('--low',type=int,default=0)
    p.add_argument('--factor',type=int,default=3)
    p.add_argument('--samples',type=int,default=1)
    args=p.parse_args()
    with compile_local('boundary_cover',('-march=native',)) as lib:
        if args.check: check(lib)
        ts=[(2**i)*(j+args.samples)//args.samples for i in range(args.lo,args.hi+1) for j in range(args.samples)]
        scan=Scan(lib,max(ts),max(ts)*args.factor)
        par=(args.gap,args.phase,args.low)
        print('gap phase low factor',*par,args.factor)
        print('t delta',*fields,flush=True)
        for t in ts:
            v=scan(t,t*args.factor,*par)
            verify(t,v,*par)
            print(t,v['n']-t,*v.values(),flush=True)
