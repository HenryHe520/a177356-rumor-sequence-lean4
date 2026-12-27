"""Census by distinct unit endpoint. Use the same R32 engine as survey.py."""
from pathlib import Path
import sys
from collections import defaultdict,Counter
from check_spikes import m4
# contacts() is shared with the mask survey and stops at the first 0, 1, or 2.
from first_contact import contacts
n=int(sys.argv[1]) if len(sys.argv)>1 else 4194304
out=contacts(n)
def edge(s):
    x=s+1
    c=0
    while x<=n:
        m,b=divmod(out[x],4)
        if b!=2:return (m if b else 0),c
        assert m>x
        x=m
        c+=1
    return 0,c

def fate(t):
    x=t+1
    while x<=n:
        m,b=divmod(out[x],4)
        if not m:return 0
        if b==0:return m
        x=m+(b==1)
    return 0

def confirm(s,t,expect):
    z=1
    seen=[]
    for m in range(s+1,t+1):
        z=2*z%m
        assert z>0
        if z==1:assert m==t
        if z==2 and m>s+1:seen.append(m)
    assert z==1 and len(seen)==expect
    return seen

def follow(t,d):
    z=1
    for m in range(t+1,d+1):
        z=2*z%m
        if not z:assert m==d
    assert z==0

P=defaultdict(list)
for s in range(27,n,4):
    if s%16 not in (11,15):continue
    t,c=edge(s)
    if t:
        assert t%16 in (11,15)
        P[t].append((s,c))
print('horizon',n,'complete first edges',sum(map(len,P.values())), 'distinct endpoints',len(P))
T={t:max(c for s,c in group) for t,group in P.items()}
D={t:fate(t) for t in P}
print('endpoint maximum c, status',Counter((v,'dead' if D[t] else 'open') for t,v in T.items()))
print('first segment c, status',Counter((c,'dead' if D[t] else 'open') for t,g in P.items() for _,c in g))
for t in sorted(P):
    if T[t]<2:continue
    g=[(s,c) for s,c in P[t] if c>=2]
    examples=set()
    for s,c in g:
        v=confirm(s,t,c)
        examples.add(tuple(v[-2:]))
    if D[t]:follow(t,D[t])
    print('endpoint',t,'counts',dict(Counter(c for s,c in g)),'last mirror pairs',sorted(examples)[:12],'death or 0 if unknown',D[t])
# A genuine penultimate mirror hit at M>=32 must pass the four-step test.
# The two following contacts must have labels V, U.
for mode in ('all','four'):
    pairs=defaultdict(list)
    for M in range(18,n+1,2):
        if mode=='four' and not m4(M)&2:continue
        b,r=divmod(out[M],4)
        if r!=2:continue
        t,r=divmod(out[b],4)
        if r==1:pairs[t].append((M,b))
    print(mode,'candidate VVU pairs',sum(map(len,pairs.values())),'distinct endpoints',len(pairs),
          'open',sum(not fate(t) for t in pairs),'first open',min((t for t in pairs if not fate(t)),default=None))
    if len(pairs)<25:print('endpoint, multiplicity, death',[(t,len(g),fate(t)) for t,g in sorted(pairs.items())])
    assert all(t in pairs for t in P if T[t]>=2)
print('PASS endpoint census and replay')
