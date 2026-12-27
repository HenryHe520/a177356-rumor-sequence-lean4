"""Independent integer checks for the lexicographic and unit reductions."""
from collections import Counter
from itertools import product
from math import isqrt

def tiny():
    tests = 0
    for t in range(1, 25):
        known = {x: [] for x in range(1,t+1)}
        for h in range(1,13):
            for tail in product(range(2),repeat=h-1):
                w = tail + (1,)
                n = sum((t+i)*b*(1<<(h-i)) for i,b in enumerate(w,1))
                x, rem = divmod(n,1<<h)
                if rem==0 and x in known:
                    known[x].append(w)
            for x,words in known.items():
                z,greedy = x,()
                seen = False
                for m in range(t+1,t+h+1):
                    seen |= m>t+1 and z==1
                    mirror = 2*z==m+2
                    q,z = divmod(2*z,m)
                    greedy += (q,)
                if z:
                    assert any(len(w)==h for w in words) == (seen and mirror)
                    assert all(w+(0,)*(h-len(w))<greedy for w in words)
                else:
                    assert max(w+(0,)*(h-len(w)) for w in words)==greedy
                tests += 1
    print('Direct weighted enumeration:',tests,'seed/horizon checks passed')

def history(u, start):
    # Every earlier history reaches a legal seed at 'start'.
    # At the previous layer m-1 only the quotients 0 and 1 are possible.
    states = {1}
    for m in range(u,start,-1):
        states = {v//2 for z in states if z<m for v in (z,z+m) if v%2==0}
        if not states: return False
    x=min(states)
    for m in range(start+1,u+1):
        x=2*x%m
    assert x==1
    return True

def visit(u):
    z=2
    for m in range(u+2,100*u+1):
        z=2*z%m
        if z<=2:return (m,z)
    raise AssertionError(('unresolved',u))

def long_units(limit):
    def hits(start,lo,hi):
        s=set(range(1,start+1))
        found=set()
        for m in range(start+1,hi+1):
            s={2*x%m for x in s}
            if m>=lo and 1 in s:found.add(m)
        return found
    def scan(lo,hi):
        possible=hits(hi//2,lo,hi)
        if not possible or lo//2==hi//2:return possible
        known=hits(lo//2,lo,hi)
        assert known<=possible
        if possible==known:return known
        mid=(lo+hi)//2
        return scan(lo,mid)|scan(mid+1,hi)
    a=16
    out=set()
    while a<=limit:
        b=min(limit,3*a//2-1)
        out.update(scan(a,b))
        a=b+1
    return sorted(out)

def probes():
    limit=262144
    candidates = [u for u in range(16,limit+1) if u%16 in (11,15)]
    long = long_units(limit)
    assert set(long)<=set(candidates)
    assert [u for u in long if u<=8192]==[u for u in candidates if u<=8192 and history(u,u//2)]
    assert not history(31,15)
    print('Inverse cross-check through 8192 passed')
    visits = {u:visit(u) for u in long}
    selected = [u for u,(m,z) in visits.items() if z==2]
    print('16..262144 classes / LongUnit / TwoFirst:',len(candidates),len(long),len(selected))
    print('First small visits after forced 2 (layer, value):',visits)
    print('Counts:',dict(Counter(z for m,z in visits.values())))
    assert selected==[17855,54223] and len(long)==13
    for u in selected:
        z=1
        for m in range(u+1,1000001):
            z=2*z%m
            if z==0:break
        assert z==0
        start=isqrt(u)
        states=set(range(1,start+1))
        for layer in range(start+1,u+1):
            states={2*x%layer for x in states}
        print('Probe',u,'dies at',m,'history from floor(sqrt(u)):',1 in states)

def records(t,x):
    # Keep only the greatest prefix at each remainder. Continuations depend
    # only on that remainder and layer. Compare at equal length after padding.
    table={x:0}
    z=x
    record_layers=[]
    for m in range(t+1,100001):
        old=table.get(0,-1)
        nxt={}
        for r,c in table.items():
            for b in (0,1):
                y=2*r-b*m
                if 0<=y<=m+1:
                    nxt[y]=max(nxt.get(y,-1),2*c+b)
        table=nxt
        if 0 in table and table[0]>2*old:
            record_layers.append(m)
        z=2*z%m
        if z==0:break
        assert table[z]==max(table.values())
    assert z==0 and table[0]==max(table.values())
    print('Lexicographic record layers from', (t,x),record_layers)
    if t==207: assert record_layers[0]==230 and record_layers[-1]==12230

if __name__=='__main__':
    tiny()
    probes()
    for t,x in [(31,1),(32,2),(207,1)]:
        records(t,x)
    print('PASS integer diagnostics')
