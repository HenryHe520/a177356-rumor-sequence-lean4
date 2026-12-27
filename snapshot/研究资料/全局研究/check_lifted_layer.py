"""All initial values, with several vertical lifts of the same product mask."""
from check_packed_layer import Packed,Table,product,configure,U,Chunks,fold,here,compile_local
import ctypes as ct
import argparse, hashlib, os
from time import monotonic
from pathlib import Path

class Status(ct.Structure):
    _fields_=[("size",ct.c_uint32),("load",ct.c_uint32)]+[(k,U) for k in
        ("total","free","page","pagefree","virtual","virtualfree","ext")]

def available():
    if os.name!="nt":return 1<<60
    s=Status(size=ct.sizeof(Status))
    assert ct.windll.kernel32.GlobalMemoryStatusEx(ct.byref(s))
    return min(s.free,s.pagefree)

def measure(lib,n,h):
    a=(U*(1<<(h-7)))()
    lib.initial(2*n,h,a,type(a)())
    length=int.from_bytes(a,'little').bit_count()
    assert length
    return ((1+(n+1)//2//(1<<(h-1)))*length+63)//64

def choose(lib,n,j,h):
    candidates=sorted({max(1,j*(32+i)//32) for i in range(-10,12)})
    few=sorted((measure(lib,n+a,min(h,16)),a) for a in candidates)[:8]
    words,delta=min((measure(lib,n+a,h),a) for _,a in few)
    t=Table(lib,n+delta,h)
    assert t.words==words
    return t

def send(lib,n,src,to=None,capacity=None):
    p=Packed(n=n)
    if to is not None:
        assert capacity is None and to.n>=n
        both=to.words+(src.words if isinstance(src,Table) else 0)
        if both*8>(3800<<20) or to.words*8>(2100<<20) or available() < to.words*8+(1350<<20):
            raise MemoryError(to.words*8,both*8,available())
        to.data=(U*to.words)()
        p.span,p.jump,p.lim=to.span,to.n-n,(to.n+1)//2
        p.data,p.rank=ct.addressof(to.data),ct.addressof(to.rank)
        p.nwords,p.length=to.words,to.length
    if isinstance(src,Table):
        assert src.n==n
        out=None if to else (U*capacity)()
        rc=lib.packed_jump(ct.byref(p),src.data,src.words,src.span,src.length,src.pos,
                           out,capacity or 0)
    else:
        k,l,v,u=src
        base=2*n-l
        assert to and base%(1<<(k+l+1))==0
        rc=lib.product_jump(ct.byref(p),k,l,v,len(v),u,len(u))
        assert p.checked==len(v)*len(u)*(base>>(k+l+1))
    if rc!=1:raise RuntimeError(rc)
    if to is None:
        assert p.checked==capacity
        return out
    assert 1<=p.written<=p.checked<=(n+1)//2
    to.rank=None
    return p.written,p.checked

def audit(lib):
    tests=total=0
    for k in (2,4,6,8,10):
        for l in range(2,17-k,2):
            if k+l<8:continue
            for b in (2,3,4,5):
                t=b*(1<<(k+l+1))-k
                raw=set(range(1,(t+2)//2+1))
                for s in range(t+1,t+k+l+1):raw=fold.short_step(s,raw)
                n=s//2
                a=Table(lib,n,8)
                c,r=send(lib,n,product(k,l),a)
                assert r==c==len(raw)
                assert {2*y for y in send(lib,n,a,capacity=c)}==raw
                for j in (1,7,31,73):
                    z=choose(lib,n,j,8)
                    d,r=send(lib,n,a,z)
                    for m in range(2*n+1,2*z.n+1):raw=fold.short_step(m,raw)
                    assert r==c and d==len(raw)
                    assert {2*y for y in send(lib,z.n,z,capacity=d)}==raw
                    tests+=1
                    total+=r
                    n,a,c=z.n,z,d
    print("checks",tests,"states",total,flush=True)

def store_list(file,t,n,c,a):
    temp=file.with_suffix(".new")
    b=ct.string_at(ct.addressof(a),8*c)
    with temp.open("wb") as out:
        out.write(f"{t} {n} {c} {hashlib.sha256(b).hexdigest()}\n".encode("ascii"))
        out.write(b)
    temp.replace(file)

def load_list(file,t):
    with file.open("rb") as f:
        row=f.readline().decode("ascii").split()
        r,n,c=map(int,row[:3])
        b=f.read()
    assert r==t and c*8==len(b) and c>=2 and hashlib.sha256(b).hexdigest()==row[3]
    return n,c,(U*c).from_buffer_copy(b)

def check_ref(lib,m,y):
    points=[tuple(map(int,row.split())) for row in
        (here/"absolute_center37.tsv").read_text(encoding="ascii").splitlines() if row.strip()]
    t,z=max(pair for pair in points if pair[0]<=m)
    assert not (t-z)%2
    d=(t+2-z)//2
    print("reference from",t,d,flush=True)
    while t<m:
        e=min(t+(1<<26),m)
        d=lib.replay(t,d,e)
        t=e
    print("reference",m,d,"observed",y,flush=True)
    assert d==y

def run(lib,k=20,l=16,b=2,h=24,cut=8_000_000,cap=1<<43,resume=False,plan=False):
    t=b*(1<<(k+l+1))-k
    assert k+l<=40 and 8<=h<=k+l and 2<t<cap<=1<<46 and not cap%2
    checkpoint=here/f"fold_lift_{t}.bin"
    print('t k l b h cut cap',t,k,l,b,h,cut,cap,flush=True)
    start=monotonic()
    work=0
    if resume:
        n,c,a=load_list(checkpoint,t)
        print("resume",2*n,c,flush=True)
    else:
        src=product(k,l)
        print('tables lifts count',len(src[-2]),len(src[-1]),b,len(src[-2])*len(src[-1])*b,flush=True)
        n=(t+k+l)//2
        c=None
        while c is None or c>cut:
            to=choose(lib,n,(2*n-t)//3,h)
            if plan:
                size=8*(to.words+(src.words if isinstance(src,Table) else 0))
                print("budget",2*to.n-t,8*to.words,size,available(),flush=True)
                n,src=to.n,to
                if 2*n-t>100_000:return
                continue
            d,r=send(lib,n,src,to)
            assert d>1 and (c is None or r==c)
            work+=r*(to.n-n)
            print('packed',2*to.n,d,r,to.words*8,work,round(monotonic()-start,2),flush=True)
            n,c,src=to.n,d,to
            del to
        a=send(lib,n,src,capacity=c)
        del src
        store_list(checkpoint,t,n,c,a)
    while 2*n<cap:
        jump=min(cap//2-n,max(1,(2*n-t)//5))
        for boundary in (311022909472,353617531486,608231808384,619986226720,969355365422,
                         2071605984630,8222637803616,9242825947646):
            if 2*n<boundary:jump=min(jump,boundary//2-n)
        z,d=fold.sparse(lib,n,jump,a,c)
        work+=c*jump
        print('list',2*(n+jump),d,c,work,round(monotonic()-start,2),
              list(z[:d]) if d<=50 else '',flush=True)
        if d==1:
            m,y,pair,odd=fold.resolve(lib,n,jump,a,c)
            print('first common layer, distance, preceding half coordinates, odd predecessors',
                  m,y,pair,odd,flush=True)
            check_ref(lib,m,y)
            print('matched, seconds',round(monotonic()-start,2),flush=True)
            return m,y
        n,c,a=n+jump,d,z
        store_list(checkpoint,t,n,c,a)
    print('unsynced',2*n,c,flush=True)

if __name__=="__main__":
    arg=argparse.ArgumentParser()
    for key in ("plan","resume","check"):arg.add_argument("--"+key,action="store_true")
    arg.add_argument("--h",type=int,default=24)
    args=arg.parse_args()
    with compile_local("fold_packed",("-march=native",)) as dll:
        configure(dll)
        lib=Chunks(dll)
        try:
            if args.check:audit(lib)
            else:print("result",run(lib,plan=args.plan,resume=args.resume,h=args.h),flush=True)
        except InterruptedError:print("stopped by flag",flush=True)
