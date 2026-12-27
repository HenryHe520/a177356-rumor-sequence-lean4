"""Stream a previous bitmap from a verified local checkpoint. One full output bitmap in RAM."""
import ctypes as ct
import argparse
from hashlib import sha256
from pathlib import Path
from time import monotonic
from tempfile import TemporaryDirectory
from shutil import disk_usage
from check_lifted_layer import (Packed,Table,product,configure,Chunks,fold,here,compile_local,U,
                                choose,available,load_list,store_list,check_ref)
from check_packed_layer import V
from transport_orientations38 import V3,Z,H,J
T=(1<<39)-20
W=here/"stream39.bitmap"
CHECKPOINT=here/f"fold_lift_{T}.bin"
CHUNK=1<<21
CUT=42_000_000


def bind(lib):
    configure(lib)
    f=lib.packed_piece
    f.argtypes=[V,V,U,U,U,U,V,V,U]
    f.restype=ct.c_int


def commit(lib,t,table,c,file):
    body=memoryview(table.data).cast('B')
    if disk_usage(here).free<len(body)+(3<<30):raise OSError("space")
    tmp=file.with_suffix(".writing")
    header=f"{t} {table.n} {table.span} {table.length} {table.words} {c}\n".encode("ascii")
    digest=sha256(header)
    try:
        with tmp.open("wb") as fp:
            fp.write(header)
            for i in range(0,len(body),8*CHUNK):
                if lib.poll():raise InterruptedError()
                p=body[i:i+8*CHUNK]
                assert fp.write(p)==len(p)
                digest.update(p)
            fp.write(digest.digest())
        tmp.replace(file)
    finally:
        if tmp.exists():tmp.unlink()


def reload(lib,t,file):
    with file.open("rb") as fp:h=fp.readline()
    a,n,span,length,words,c=map(int,h.split())
    assert a==t and span.bit_count()==1 and span<=(1<<25)
    assert file.stat().st_size==len(h)+8*words+32
    table=Table(lib,n,span.bit_length())
    assert (table.length,table.words)==(length,words)
    table.rank=None
    return table,c


def send(lib,t,n,source,to=None,capacity=0,piece=CHUNK):
    work=Packed(n=n)
    if to is not None:
        assert not capacity and to.n>=n
        size=8*to.words
        if size>(3760<<20) or available()<size+(1500<<20):raise MemoryError(size,available())
        to.data=(U*to.words)()
        work.span,work.jump,work.lim=to.span,to.n-n,(to.n+1)//2
        work.data,work.rank=ct.addressof(to.data),ct.addressof(to.rank)
        work.nwords,work.length=to.words,to.length
    if isinstance(source,Path):
        src,c=reload(lib,t,source)
        assert n==src.n
        output=(U*capacity)() if capacity else None
        assert to or c==capacity
        chunk=(U*min(piece,src.words))()
        raw=memoryview(chunk).cast("B")
        with source.open("rb") as fp:
            digest=sha256(fp.readline())
            for i in range(0,src.words,piece):
                if lib.poll():raise InterruptedError()
                k=min(piece,src.words-i)
                v=raw[:8*k]
                assert fp.readinto(v)==len(v)
                digest.update(v)
                code=lib.packed_piece(ct.byref(work),chunk,i,k,src.span,src.length,src.pos,
                                      output,capacity)
                if code!=1:raise RuntimeError(code)
            assert fp.read()==digest.digest()
        assert work.checked==c
    else:
        k,l,v,u=source
        base=2*n-l
        assert to and base==t+k and base%(1<<(k+l+1))==0
        code=lib.product_jump(ct.byref(work),k,l,v,len(v),u,len(u))
        if code!=1:raise RuntimeError(code)
        assert work.checked==len(v)*len(u)*(base>>(k+l+1))
    if not to:return output
    to.rank=None
    assert 1<=work.written<=work.checked<=(n+1)//2
    return work.written,work.checked


def audit(lib):
    count=cells=0
    with TemporaryDirectory(dir=here) as d:
        testfile=Path(d)/"test.bitmap"
        for k,l in [(4,4),(6,4),(4,8),(10,4),(8,8)]:
            for mult in (1,2,3,4):
                t=(mult<<(k+l+1))-k
                raw=set(range(1,(t+2)//2+1))
                src=product(k,l)
                n=(t+k+l)//2
                a=t
                step=0
                for jump in (0,8,1,24,2):
                    target=Table(lib,n+jump,8+step%2*2)
                    c,r=send(lib,t,n,src,target,piece=5)
                    n=target.n
                    for i in range(a+1,2*n+1):raw=fold.short_step(i,raw)
                    a=2*n
                    assert c==len(raw)
                    commit(lib,t,target,c,testfile)
                    src=testfile
                    out=send(lib,t,n,src,capacity=c,piece=7)
                    assert {2*x for x in out}==raw
                    step+=1
                    count+=1
                    cells+=r
    print("stream tests",count,"states",cells,flush=True)

def target(lib,n):
    dist=(2*n-T)//3
    for h in (24,26):
        to=choose(lib,n,dist,h)
        if to.words*8<=3760<<20:return to
    raise MemoryError(to.words*8)


def run(lib,resume=False,plan=False):
    if not __debug__:raise RuntimeError("checks required")
    cap=1<<45
    print("T cut cap",T,CUT,cap,flush=True)
    start=monotonic()
    work=0
    if resume and CHECKPOINT.exists():
        n,c,a=load_list(CHECKPOINT,T)
        print("resume list",2*n,c,flush=True)
    else:
        if resume and W.exists():
            prev,c=reload(lib,T,W)
            n,src=prev.n,W
            print("resume packed",2*n,c,flush=True)
            del prev
        else:
            if not plan and (W.exists() or CHECKPOINT.exists()):raise FileExistsError("use --resume")
            src=product(20,18)
            print("table lengths and initial states",len(src[2]),len(src[3]),
                  len(src[2])*len(src[3]),flush=True)
            n,c=(T+38)//2,None
        while c is None or c>CUT:
            if lib.poll():raise InterruptedError()
            to=target(lib,n)
            if plan:
                n=to.n
                print("budget",2*n-T,8*to.words,available(),flush=True)
                del to
                if 2*n-T>100000:return
                continue
            d,r=send(lib,T,n,src,to)
            assert d>1 and (c is None or r==c)
            work+=r*(to.n-n)
            commit(lib,T,to,d,W)
            print("packed",2*to.n,d,r,8*to.words,work,round(monotonic()-start,2),flush=True)
            n,c,src=to.n,d,W
            del to
        a=send(lib,T,n,W,capacity=c)
        store_list(CHECKPOINT,T,n,c,a)
        W.unlink()
    while 2*n<cap:
        jump=min(cap//2-n,max(1,(2*n-T)//5))
        for boundary in (608231808384,619986226720,758029554638,V3,Z,H,J):
            if 2*n<boundary:jump=min(jump,boundary//2-n)
        z,d=fold.sparse(lib,n,jump,a,c)
        work+=c*jump
        print("list",2*(n+jump),d,c,work,round(monotonic()-start,2),
              list(z[:d]) if d<=50 else "",flush=True)
        if d==1:
            m,y,pair,odd=fold.resolve(lib,n,jump,a,c)
            print("first common layer, distance, preceding half coordinates, odd predecessors",
                  m,y,pair,odd,flush=True)
            check_ref(lib,m,y)
            print("matched, seconds",round(monotonic()-start,2),flush=True)
            return m,y
        if d<=10_000_000<c:store_list(here/"lift39_seed.bin",T,n+jump,d,z)
        n,c,a=n+jump,d,z
        store_list(CHECKPOINT,T,n,c,a)
    print("unsynced",2*n,c,flush=True)


if __name__=="__main__":
    arg=argparse.ArgumentParser()
    for key in ("plan","resume","check"):arg.add_argument("--"+key,action="store_true")
    args=arg.parse_args()
    with compile_local("fold_stream",("-march=native",)) as dll:
        bind(dll)
        lib=Chunks(dll)
        try:
            if args.check:audit(lib)
            else:print("result",run(lib,plan=args.plan,resume=args.resume),flush=True)
        except InterruptedError:print("stopped by flag",flush=True)
