"""Real odd-only endpoints left after complete pairing. No floating point."""
import sys
import ctypes as ct
from route import compile_local
from pathlib import Path
from collections import Counter
here=Path(__file__).resolve().parent
def forms(H):
    for s in (here/'pairing_8192.tsv').read_text().splitlines()[1:]:
        h,*vs=map(int,s.split())
        if h>H: return
        for v in vs:
            l=(v&-v).bit_length()-1
            b=l+max(0,h-15)
            yield h,b,v>>l

def W(x):
    return sum((x&(1<<i))*i for i in range(x.bit_length()))
def brute(h,b,u):
    s=u<<b
    M=1<<h
    L=[]
    pre=[(s*x-W(x))%(2*M) for x in range(M)]
    for a in range(3,h+2,2):
        C=[0,0]
        for x,f in enumerate(pre):
            if x%(1<<(a-1)) and (f+(1<<a))%M==0:C[(f+(1<<a))//M%2]+=1
        if not C[0] and C[1]:L.append((a,C[1]))
    return L

def forward(h,b,u):
    s=(((10<<h)>>b)+u)<<b
    t=s-h
    A=Counter()
    E=set()
    for r in range(1,t):
        z=r
        for m in range(t+1,s+1):
            z=2*z%m
        if not z: continue
        if r%2:A[s+2-z]+=1
        else:E.add(s+2-z)
    unsorted=[x for x in A if x not in E]
    assert all(x==1<<(x.bit_length()-1) for x in unsorted)
    return sorted((x.bit_length()-1,A[x]) for x in unsorted)
def lookup(H,records):
    J=ct.c_int
    cap=200000
    Y=(J*(3*cap))()
    C=(J*(3*len(records)))(*(i for row in records for i in row))
    Z=(ct.c_uint64*2)()
    with compile_local('border_sources',('-march=native',)) as lib:
        lib.check.argtypes=[J,J,ct.POINTER(J),ct.POINTER(J),J,ct.POINTER(ct.c_uint64)]
        lib.check.restype=J
        n=lib.check(H,len(records),C,Y,cap,Z)
    assert n>=0,n
    results={v:[] for v in records}
    for i in range(n):
        j,k,c=Y[3*i:3*i+3]
        assert 2<=k<=records[j][0] and k%2==0 and c>0
        results[records[j]].append((k+1,c))
    for v in results:results[v].sort()
    print('rows',len(records),'max depth',H,'prefix updates',Z[0],'active cases',Z[1])
    return results

if __name__=='__main__':
    H=int(sys.argv[1]) if len(sys.argv)>1 else 8192
    assert 10<=H<=8192
    allrows=list(forms(H))
    simple=[(h,b,u) for h,b,u in allrows if h>=2*b]
    assert all(h<=10 for h,b,u in simple)
    res=lookup(H,[v for v in allrows if v not in simple])
    res.update({v:brute(*v) for v in simple})
    assert len(res)==len(allrows)
    for v in allrows:
        if v[0]<=10:assert res[v]==brute(*v)==forward(*v),(v,res[v])
    print('direct forward comparisons',sum(v[0]<=10 for v in allrows))
    left=[v for v in allrows if res[v]]
    print('total records',len(allrows),'with exceptions',len(left),
          'endpoints',sum(len(res[v]) for v in left))
    print('distribution of number of endpoints',Counter(len(res[v]) for v in allrows))
    print('distribution of exponent',Counter(a for v in left for a,m in res[v]).most_common(25))
    print('first',[(v,res[v]) for v in left[:24]])
    print('last',[(v,res[v]) for v in left[-5:]])
    print('max odd sources',max((m,v,a) for v in left for a,m in res[v]))
    with (here/('odd_sources_'+str(H)+'.tsv')).open('w',encoding='ascii') as fp:
        print('h','d','u','a','odd_sources',sep='\t',file=fp)
        for h,b,u in left:
            for a,m in res[h,b,u]:
                print(h,h-b,u,a,m,sep='\t',file=fp)
