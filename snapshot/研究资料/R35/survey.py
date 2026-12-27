"""Check contact masks and shifts on completed prefixes."""
from first_contact import contacts
from collections import Counter, defaultdict
import sys
n=int(sys.argv[1]) if len(sys.argv)>1 else 4194304
from check_spikes import m4,mask,costs
from functools import lru_cache
from math import prod
out=contacts(n)
@lru_cache(maxsize=None)
def cached(m,h):
    v=mask(m,h)
    if h==4:assert m4(m)==v
    return v

stats=Counter()
labels=Counter()
samples={}
rows=defaultdict(Counter)
shifts=defaultdict(Counter)
for s in range(27,n,4):
    if s%16 not in (11,15):continue
    stats['eligible']+=1
    x=s+1
    contacts_list=[]
    c=[]
    steps=0
    while x<=n:
        m,b=divmod(out[x],4)
        if not m or b==0:
            stats['open' if not m else 'dead']+=1
            break
        if b==2:
            steps+=1
            contacts_list.append((m,2))
            x=m
        else:
            c.append(steps)
            steps=0
            x=m+1
            contacts_list.append((x,1))
    if not c:continue
    nletters=len(c)+sum(c)
    seq=[(s+1,1)]+contacts_list[:nletters-1]
    assert len(seq)==nletters
    assert costs([b==2 for _,b in seq])==prod(max(1,a) for a in c)
    stats['first c='+str(c[0])]+=1
    stats['complete']+=1
    stats['has spikes']+=int(max(c)>=2)
    stats['length>=2']+=int(len(c)>=2)
    for (u,b),(v,d) in zip(seq,seq[1:]):
        if d==b==2:
            labels[(u%32,v%32)]+=1
            assert (v-u)%8!=4
    samples.setdefault(tuple(c),(s,seq,contacts_list[nletters-1][0]-1))
    for h in (4,16,64,256):
        t=[1]+[cached(m,min(h,m-1-s)) for m,b in seq[1:]]
        assert all(x&b for x,(_,b) in zip(t,seq))
        r=rows[h]
        r['unknown']+=t.count(3)
        r['visible VV']+=int(any(b==a==2 for b,a in zip(t,t[1:])))
        near=sum(x==3 and ((i and t[i-1]&2) or (i+1<len(t) and t[i+1]&2))!=0 for i,x in enumerate(t))
        upper=3**near*costs([x==2 for x in t])
        true=prod(max(1,a) for a in c)
        assert upper>=true
        r['exact upper']+=int(upper==true)
        r['certified no spikes']+=int(upper==1)
        if h in (4,64):
            for L in range(2,6):
                if len(t)<=L:break
                w=shifts[h,L]
                w['eligible prefixes']+=1
                w['true mismatch']+=int(any(u[1]!=v[1] for u,v in zip(seq,seq[L:])))
                w['forced mismatch']+=int(any(not (u&v) for u,v in zip(t,t[L:])))
print('horizon',n,'counts by eligible start, using longest completed prefix',dict(stats))
print('VV pairs by residue counted with multiplicity',sorted(labels.items()))
for h in sorted(rows):print('depth',h,dict(rows[h]))
for h,L in sorted(shifts):print('depth',h,'shift',L,dict(shifts[h,L]))
print('distinct complete count words',len(samples))
for c,(s,seq,end) in sorted(samples.items()):
    z=1
    replay=[]
    for m in range(s+1,end+1):
        prev=z
        z=2*z%m
        assert z>0
        if z==2:replay.append((m,1 if prev==1 else 2))
    assert z==1 and replay==seq
    if max(c)>1 or c==(1,1):
        print('witness',s,c,'hits',seq,'end',end)
print('PASS arithmetic masks and shift checks, all representative words replayed')
