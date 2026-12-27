"""Recover every completed word up to actual death, using two live states at 2^24."""
from first_contact import I,C,cc,here,tempfile,subprocess,os,Path
from collections import Counter
from math import prod
import _ctypes
n,end,cap=2**22,2**24,32
count=n//8-2
with tempfile.TemporaryDirectory(dir=here) as d:
    dll=Path(d)/'histories.dll'
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'histories.c'],cwd=here,check=True)
    lib=C.CDLL(str(dll))
    try:
        lib.histories.argtypes=[I]*3+[C.POINTER(I)]*6
        lib.histories.restype=I
        a=I*(count+1)
        hist=(I*((count+1)*cap))()
        lengths=a()
        finish=a()
        status=lib.histories(n,end,cap,(I*(3*(count+1)))(),(I*(end+1))(),a(),hist,lengths,finish)
        assert status==0,status
    finally:
        _ctypes.FreeLibrary(lib._handle)
    live=Counter(x for x in finish if x)
    print('distinct live residues at',end,live,flush=True)
    assert len(live)==2 and sum(live.values())==168256
    dll=Path(d)/'trace.dll'
    subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'trace.c'],cwd=here,check=True)
    W=C.c_ulonglong
    cb=C.CFUNCTYPE(None,W,W,W)
    @cb
    def hit(m,z,v):
        if z!=2 or v!=1:events.append((m,z))
    lib=C.CDLL(str(dll))
    tails={0:[]}
    try:
        lib.trace.argtypes=[W,W,W,cb]
        lib.trace.restype=W
        for z in live:
            events=[]
            u=lib.trace(end,2**27,z,hit)
            assert (u,live[z]) in ((64991392,140612),(69226338,27644))
            assert lib.trace(2**27,2**32,u,hit)==0
            print('tail',z,events,flush=True)
            tails[z]=events
            assert events==[(302467995,1),(753950542,2),(1449322158,0)]
    finally:
        _ctypes.FreeLibrary(lib._handle)

products=Counter()
digits=Counter()
words=Counter()
example={}
deaths=Counter()
U=Counter()
for j in range(1,count+1):
    s=27+16*((j-1)//2)+4*((j-1)%2)
    events=[divmod(hist[j*cap+l],4) for l in range(lengths[j])]+tails[finish[j]]
    assert events[-1][1]==0 and s%16 in (11,15)
    deaths[events[-1][0]]+=1
    c=[]
    r=0
    for m,z in events[:-1]:
        assert z in (1,2)
        if z==1:
            c.append(r)
            r=0
        else:r+=1
    c=tuple(c)
    U[len(c)]+=1
    words[c]+=1
    products[prod(max(1,x) for x in c)]+=1
    digits.update(c)
    example.setdefault(c,(s,events))
assert s==n-1
assert max(deaths)==1449322158 and deaths[max(deaths)]==168256
assert sum(deaths[x] for x in deaths if x<=n)==192935
print('all',count,'distinct completed words',len(words),'returns per start',sorted(U.items()))
print('c frequencies with multiplicity',sorted(digits.items()))
print('2^B distribution',sorted(products.items()))
print('last death',max(deaths),'starts',deaths[max(deaths)])
for w in sorted(words):
    if len(w)==max(U) or prod(max(1,x) for x in w)==max(products) or max(w,default=0)==max(digits):
        print('extreme word',w,'starts',words[w],'witness',example[w])
print('PASS full histories, cutoff and final deaths')
