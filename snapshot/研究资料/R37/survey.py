"""Strict live mergers and shifted terminal words, never comparing absorbed zeros."""
from pathlib import Path
import os,sys,ctypes as C,subprocess,tempfile,_ctypes
from collections import Counter
here=Path(__file__).resolve().parent
cc=Path.home()/'.elan/toolchains'/'leanprover--lean4---v4.33.1'/'bin'/'leanc.exe'
I=C.c_uint32
class Row(C.Structure):
    _fields_=[(k,I) for k in ('parent','at','value','end','code')]
def scan(n,stop,extend=False):
    assert 8<=n<=stop<=1<<25
    with tempfile.TemporaryDirectory(dir=here) as d:
        dll=Path(d)/'join.dll'
        subprocess.run([os.environ.get('LEANC',str(cc)),'-O3','-shared','-o',str(dll),'join.c'],cwd=here,check=True)
        lib=C.CDLL(str(dll))
        try:
            lib.scan.argtypes=[I,I,C.POINTER(I),C.POINTER(I),C.POINTER(Row)]
            lib.scan.restype=I
            data=(Row*(n+1))()
            peak=lib.scan(n,stop,(I*(3*(n+1)))(),(I*(stop+1))(),data)
            print('seeds 5..',n,'horizon',stop,'peak',peak,flush=True)
            if extend:finish(lib,data,n,stop)
        finally:_ctypes.FreeLibrary(lib._handle)
    return data
def finish(lib,data,n,stop):
    from check import moment,word,templates
    dictionary=templates()
    W=C.c_uint64
    roots=[u for u in range(5,n,2) if not data[u].parent and not data[u].end]
    print('remaining roots',roots,flush=True)
    lib.extend.argtypes=[I,I,I,C.POINTER(Row),C.POINTER(W),C.POINTER(W),I]
    lib.extend.restype=I
    stats=(W*(6*len(roots)))()
    moments=(W*256)(*map(moment,range(256)))
    assert stop-8>max(501696,n)
    status=lib.extend(n,stop-8,1500000000,data,moments,stats,len(roots))
    print('extension status',status,flush=True)
    assert status==0
    for i,u in enumerate(roots):
        t,x,y,b,c,j=stats[6*i:6*i+6]
        assert u==t and 0<y<b and b>=stop-8
        if j:
            assert j<=i and stats[6*(j-1)+3]>=b
            r=roots[j-1]
            assert r<u and data[r].end>b
            data[u].end=data[r].end
            print('root',u,'at stop-8',x,'joins',r,'layer',b,'value',y,'end',data[u].end)
        else:
            assert word(b,y,8)==(8,c)
            for s,m,z,v in dictionary[c]:
                q,e=divmod(b+8-m,256)
                assert q>0 and not e and z+c*q==y
            data[u].end=b+8
            print('root',u,'at stop-8',x,'hits B y c',b,y,c,'end',b+8)
    for u in range(5,n,2):
        p=data[u]
        if p.parent:
            assert 5<=p.parent<u and u<=p.at<data[p.parent].end and 0<p.value<p.at
            assert p.end in [0,data[p.parent].end]
            p.end=data[p.parent].end
        assert p.end>u
    ends=Counter(data[u].end for u in range(5,n,2))
    print('verified',sum(ends.values()),'distinct endpoints',len(ends),'largest',max(ends),'count',ends[max(ends)])
    print('eligible for h=8 shifted templates',sum(1 for u in range(501697,n,2) if data[u].end>=u+8))
    print('PASS')
def brute(n,stop):
    table={}
    for u in range(5,n,2):
        z=1; code=0; at=parent=value=end=0
        for m in range(u,stop+1):
            if m>u:
                b,z=divmod(2*z,m);code=(code*2+b)%2**32
            if z==0:
                end=m
                break
            if not at:
                if (m,z) in table:parent,at,value=table[m,z],m,z
                else:table[m,z]=u
        yield u,(parent,at,value,end,code)
def crosscheck():
    rows=scan(2048,8192)
    for u,v in brute(2048,8192):
        p=rows[u]
        assert (p.parent,p.at,p.value,p.end)==v[:4] and (not p.end or p.code==v[4]),(u,v)
    print('independent check of 1022 seeds PASS')
def sample(rows,n,stop):
    allu=range(5,n,2)
    print('total',len(allu),'completed',sum(bool(rows[u].end) for u in allu),
          'strict live merges',sum(bool(rows[u].parent) for u in allu),
          'distinct terminal layers',len({rows[u].end for u in allu}-{0}))
    for p in range(8,n.bit_length()):
        N=1<<(p-1); H=(p-1)//2; L=2*N+H
        freq=Counter()
        for u in range(N+1,2*N,2):
            r=rows[u]
            if r.at and r.at<=L and (not r.end or r.end-r.at>=H):
                freq['merge']+=1
                if not r.end or r.end>L:freq['still_live_at_observation']+=1
            elif r.end and r.end<=L:freq['early_exception']+=1
            else:freq['live_exception']+=1
        print('N',N,'suffix >=',H,'observation',L,'starts',N//2,dict(freq))
    for u in allu:
        r=rows[u]
        if r.at and r.at>u+10 and r.end>r.at+30 and r.parent>5:
            print('live example U T A z M',u,r.parent,r.at,r.value,r.end);break
    for h in [2,3,4,5,6,7,8,9,10,11,12,13,14,16,18,20,24,28,32]:
        # Two distinct 32-bit endings certify different effective prefixes.
        # Library is based on the earliest terminal layers, not the earliest seeds.
        best={}
        mask=(1<<h)-1
        for u in allu:
            r=rows[u]
            if r.end<u+h:continue
            c=r.code&mask
            d=best.setdefault(c,{})
            if r.code not in d or (r.end,u)<d[r.code]:d[r.code]=(r.end,u)
            if len(d)>2:del d[max(d,key=d.get)]
        count=sum(len(v)==2 for v in best.values())
        bound=max((m for v in best.values() for m,t in v.values()),default=0)
        if count==1<<(h-1):
            print('full two-template library h',h,'latest endpoint',bound)
            if h==8:
                export(best)
            if h==5:
                print('h=5 templates',sorted((c,sorted(v.values())) for c,v in best.items()))
        pos=done=0
        for u in range(n//2+1,n,2):
            r=rows[u]
            if r.end<u+h:continue
            done+=1
            c=r.code&mask
            if any(m<u and code!=r.code for code,(m,t) in best[c].items()):pos+=1
        print('h',h,'one',len(best),'two',count,'upper half with h bits',done,'positive shift, earlier completed and different prefix',pos,flush=True)
def export(best):
    out=['suffix\tT\tM\tentry_z\tlast32']
    for c,v in sorted(best.items()):
        for code,(m,t) in sorted(v.items()):
            moment=sum(i<<i for i in range(8) if c>>i&1)
            x=(m*c-moment)//256
            out.append(f'{c:08b}\t{t}\t{m}\t{x}\t{code:08x}')
    (here/'templates.tsv').write_text('\n'.join(out)+'\n',encoding='ascii')
if __name__=='__main__':
    if '--extend' in sys.argv:
        scan(1<<20,1<<21,True)
        sys.exit(0)
    crosscheck()
    n=1<<(int(sys.argv[1]) if len(sys.argv)>1 else 18)
    sample(scan(n,2*n),n,2*n)
