"""Independent inverse with absorbing zero and direct replay of all early deaths."""
from route import U,compile_local,here
from collections import Counter
from pathlib import Path
from time import monotonic
import ctypes as ct
from hashlib import sha256
import argparse
T=(1<<38)-20
R=274877989768
V=ct.c_void_p
flag=here/'pause_replay.flag'

def config(lib):
    lib.backstep.argtypes=[U,V,U,V,U]
    lib.backstep.restype=U
    lib.march.argtypes=[U,U,V,V,V,U]
    lib.march.restype=None

def sweep(lib,t,m,y,cap):
    a=(U*cap)();b=(U*cap)()
    a[0]=y
    total=0;c=peak=1
    for i in range(m,t,-1):
        if not i%128 and flag.exists():raise InterruptedError()
        total+=c
        k=lib.backstep(i,a,c,b,cap)
        if k>cap:raise MemoryError(i,c)
        if not k:break
        peak=max(peak,k)
        a,b=b,a
        c=k
    else:
        return sorted(a[:c]),total,peak
    return [],total,peak

def march(lib,t,m,roots):
    last=[];first=[]
    for j in range(0,len(roots),1024):
        if flag.exists():raise InterruptedError()
        w=roots[j:j+1024]
        A=U*len(w)
        a=A(*w);b=A();d=A()
        lib.march(t,m,a,b,d,len(w))
        last.extend(b)
        first.extend(d)
    return last,first

def short(lib):
    cases=0
    for t in range(4,100,3):
        for h in (1,2,4,6,12,32,100,132):
            m=t+h
            for y in (0,1,m-1,m//2):
                check=[]
                for z in range(t):
                    r=z
                    for i in range(t+1,m+1):r=2*r%i
                    if r==y:check.append(z)
                roots,_,_=sweep(lib,t,m,y,m+1)
                assert check==roots
                z,f=march(lib,t,m,roots)
                assert all(a==y for a in z)
                cases+=1
    print("short inverse",cases,flush=True)

def main(lib,save):
    start=monotonic()
    # A true ordinary, positive predecessor of the high orientation at distance 512.
    A=[R+2-512]
    layers=[]
    for i in range(R,R-11,-1):
        A=[(r+i*q)//2 for r in A for q in (0,1) if not (r+i*q)%2 and 0<r+i*q<2*(i-1)]
        layers.append(len(A))
    assert not A
    print("backwards, high orientation at distance 512",layers,flush=True)
    roots,total,peak=sweep(lib,T,R,0,2_000_000)
    assert roots[0]==0 and len(roots)==len(set(roots))
    print("zero preimages including zero",len(roots),"processed",total,"largest",peak,
          "seconds",monotonic()-start,flush=True)
    z,f=march(lib,T,R,roots[1:]+[T])
    assert all(r==0 for r in z[:-1]) and all(i>T for i in f[:-1])
    assert z[-1]>0 and f[-1]==0
    hist=Counter(f[:-1])
    expect=dict(tuple(map(int,row.split())) for row in Path("lift38_deaths.tsv").read_text().splitlines()[1:])
    assert hist==expect
    labels=[row.split() for row in Path("lift38_labels.tsv").read_text().splitlines()[1:]]
    V=[int(row[-1]) for row in labels]
    z1,first=march(lib,T,R,V)
    z2,second=march(lib,T,R,[T+2-v for v in V])
    for j,row in enumerate(labels):
        s,even,_,d,_,v,_=row
        if even=="C":assert not first[j] and z1[j]==int(v)
        else:assert first[j]==int(s)+1 and not z1[j]
        assert z2[j]==int(v) and not second[j] and min(z2[j],R+2-z2[j])==int(d)
    print("layers",len(hist),"earliest",min(hist),"latest",max(hist),
          "first hits",sum(hist.values()),"extra start T arrives",z[-1],"samples",2*len(labels),flush=True)
    lo,_,_=sweep(lib,T,R,512,2_000_000)
    assert len(lo)==38016
    for z in (lo[0],lo[len(lo)//2],lo[-1]):
        out,first=march(lib,T,R,[z])
        assert out==[512] and first==[0]
    print("preimages of 512",len(lo),"first and last",lo[0],lo[-1],flush=True)
    if save:
        p=Path("lift38_zeros.tsv")
        with p.open("w",encoding="ascii",newline="\n") as out:
            print("root\tfirst",file=out)
            for r,i in zip(roots[1:],f[:-1]):print(r,i,sep="\t",file=out)
        print(p,sha256(p.read_bytes()).hexdigest())
    print("seconds",round(monotonic()-start,3),"OK",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--save",action="store_true")
    args=p.parse_args()
    with compile_local('audit_absorbing',('-march=native',)) as lib:
        config(lib)
        short(lib)
        try:main(lib,args.save)
        except InterruptedError:print("stopped by flag",flush=True)
