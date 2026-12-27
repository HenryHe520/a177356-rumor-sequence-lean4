"""Verify the list of odd-only terminal values via direct greedy inversion."""
import ctypes as ct
import sys
from route import compile_local
from check_border_sources import here,forms,forward
H=int(sys.argv[1]) if len(sys.argv)>1 else 8192
table=(here/('odd_sources_'+str(H)+'.tsv')).read_text().splitlines()[1:]
known={}
for line in table:
    h,d,u,a,m=map(int,line.split())
    assert (h,h-d,u) not in known
    known[h,h-d,u]=(a-1,m)
rows=list(forms(H))
assert set(known).issubset(set(rows))
main=[]
for v in rows:
    h,b,u=v
    k,m=known.get(v,(0,0))
    if h>=2*b:
        assert h<=10
        assert forward(*v)==([(k+1,m)] if k else [])
    else:
        main.append((h,b,u,k,m))
J=ct.c_int
X=(J*(5*(len(main)+1)))(0,0,0,0,0,*(q for row in main for q in row))
stats=(ct.c_uint64*2)()
with compile_local('border_inverse',('-march=native',)) as lib:
    lib.audit.argtypes=[J,J,ct.POINTER(J),ct.POINTER(ct.c_uint64)]
    lib.audit.restype=J
    n=lib.audit(H,len(main),X,stats)
if -len(main)<=n<0:
    raise ValueError(main[-n-1])
assert n==sum(1 for row in main if row[-1]),n
print('rows',len(main),'greedy checks',stats[0],'candidate pairs',stats[1])
print('odd-only rows',n,'plus direct checks',len(rows)-len(main))
print('verified',len(rows),'classes and exactly',len(known),'exceptions')
