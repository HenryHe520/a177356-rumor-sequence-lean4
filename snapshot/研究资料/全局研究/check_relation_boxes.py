import ctypes as ct
from route import compile_local
from fractions import Fraction as Q
W=ct.c_uint64


def run(lib,D,h=100):
    assert 8<=D<20000 and D%2==0
    f=lib.box_scan
    f.argtypes=[ct.c_int32]*2+[ct.c_void_p]*2+[ct.c_int32]
    f.restype=ct.c_int32
    work=(W*(5*D*D+4*D))()
    table=(W*20)()
    def scan(u):
        ret=f(D,u,work,table,h)
        assert ret>=0
        return ret,list(table)[:(ret or h)//5]
    return scan


def slow(D,u,h):
    # Enumerate each possible image cell of each starting cell independently.
    f=[[1]*D for _ in range(D)]
    out=[]
    spans=[(0,0),(u,u+1),(D-u-1,D-u),(D,D)]
    for step in range(1,h+1):
        g=[[0]*D for _ in range(D)]
        for i in range(D):
            for j in range(D):
                for x,y in spans:
                    g[i][j]+=max((f[r][s]
                          for r in range(max(0,2*i-y),min(D,2*i+2-x))
                          for s in range(max(0,2*j-r-1),min(D,2*j-r+2))),default=0)
                g[i][j]=min(g[i][j],1<<60)
        f=g
        if step%5==0:
            out.append(max(map(max,g)))
            if out[-1]<1<<(3*step//5):return step,out
    return 0,out


def direct_checks(lib):
    cnt=0
    for D in (8,10,16,24,32,44):
        scan=run(lib,D,15)
        for u in range(D//2):
            assert scan(u)==slow(D,u,15),(D,u,scan(u),slow(D,u,15))
            cnt+=1
    print("full Python comparisons",cnt,flush=True)


def group(seq):
    seq=sorted(seq)
    chunks=[]
    for x in seq:
        if chunks and chunks[-1][1]==x:chunks[-1][1]+=1
        else:chunks.append([x,x+1])
    return chunks


def verify(lib,upper=2048):
    open_u=list(range(5,32))
    print("ratio t=1/(1+R), R>=1. old bound covers initial gap",
             Q(5,64)<Q(77,897+77))
    assert Q(5,64)<Q(77,897+77)
    D=64
    total=0
    while D<=upper:
        scan=run(lib,D)
        todo=[]
        certs=[]
        for u in open_u:
            h,t=scan(u)
            if h:
                assert t[-1]<(1<<(3*h//5))
                certs.append((u,h,t[-1]))
                total+=1
            else:
                todo.append(u)
        print("D",D,"cleared",len(certs),"remain",todo)
        print("certificates (u,h,maximum)",certs,flush=True)
        if D==upper:
            print("total certificates",total)
            print("R intervals still requiring attention")
            for l,r in group(todo)[::-1]:
                print(Q(D-r,r),Q(D-l,l))
            return
        open_u=[x for y in todo for x in (2*y,2*y+1)]
        D*=2

if __name__=="__main__":
    with compile_local("relation_boxes") as lib:
        direct_checks(lib)
        verify(lib)
