from pathlib import Path
import ctypes as C, os, tempfile, subprocess, _ctypes,sys
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan/toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
U=C.c_uint32
P=C.POINTER(U)
def brute(u,times):
    old=set()
    for m in range(5,u+1):
        old={2*x%m for x in old}-{0}
        if m<u and m%2:old.add(1)
    a=list(range(u))
    when=0
    for m in range(u,times[-1]+1):
        if m>u:
            if any(a[i] and not 2*a[i]%m for i in old):when=m
            a=[2*x%m for x in a]
        if m in times:
            yield (m,len(set(a)-{0}),len({a[i] for i in old}-{0}),u-a.count(0),
                   a[1],a.count(a[1]),sum(a[i]==a[1] for i in old),when)
def run(lib):
    lib.reverse_count.argtypes=[U,U,U,P,P];lib.reverse_count.restype=U
    lib.older.argtypes=[U,P,P];lib.older.restype=U
    lib.profile.argtypes=[U,P,U,P,P,P,U,P];lib.profile.restype=U
    data=[]
    for line in (here/'records.log').read_text(encoding='utf-8-sig').splitlines():
        if not line.startswith('record '):continue
        u,f,m,_=map(int,line.split()[-4:])
        if f<u:continue
        times=sorted({u,f,min(u+u.bit_length(),f),min(u*2,f),min((u+f)//2,f),f-1})
        slot=(U*(f+1))();old=(U*u)()
        count=lib.older(u,old,slot)
        n=len(times);out=(U*(8*n))()
        assert lib.profile(u,old,count,slot,(U*(4*u))(),(U*n)(*times),n,out)==0
        rows=[tuple(out[i:i+8]) for i in range(0,len(out),8)]
        if u<=69:assert rows==list(brute(u,times))
        assert rows[-1][7]==f and not rows[-1][2] and rows[-2][2]==1
        assert rows[-2][5]<=rows[-1][5]
        if u<=5311:
            inv=lib.reverse_count(u,f,rows[-1][4],(U*f)(),(U*f)())
            assert inv==rows[-1][5]
            print('direct backwards check',u,inv,flush=True)
        assert all(r[4] and r[5] and not r[6] for r in rows)
        print('U oldAtU F fullLiveImages liveMass unitImage basin M',u,count,f,*[rows[-1][i] for i in (1,3,4,5)],m,flush=True)
        for row in rows:data.append((u,*row))
    header='U layer images olderImages liveMass unitImage unitBasin oldIntersection latestOldDeath'
    (here/'profiles.tsv').write_text(header.replace(' ','\t')+'\n'+'\n'.join('\t'.join(map(str,r)) for r in data)+'\n',encoding='ascii')
    print('PASS',len(data),'snapshots')
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=here) as d:
        dll=Path(d)/'basin.dll'
        subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'basin.c'],cwd=here,check=True)
        lib=C.CDLL(str(dll))
        try:run(lib)
        finally:_ctypes.FreeLibrary(lib._handle)
