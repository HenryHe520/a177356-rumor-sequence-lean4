"""Verify the carry formula and center-free inverse trees, on small and large scales."""
from check_contact_lift import words,contact,step_dist
from collections import Counter
from pathlib import Path
P=1<<37
T=P-20

def small(h,d,full=False):
    # An even starting residue is transferred through the suffix with no prior contact.
    M=1<<(d+1)
    tabs={j:words(h,d,j) for j in range(1,M,2)}
    suffix={x%M for tab in tabs.values() for x in tab}
    assert len(suffix)==1
    a=suffix.pop()
    rows=checked=0
    for j,tab in tabs.items():
        q=(-j*pow(a,-1,M))%M
        s=q<<(h-d)
        zeros=set()
        for x in tab:
            r=(q*x+j)>>d
            assert 0<r<=s and r%2==0 and contact(s,r,h)==(h,0)
            assert contact(s,s+2-r,h)==(h,2)
            zeros.add(r)
        assert len(zeros)==len(tab)
        if full:
            for z in range(2,s+1,2):
                want=(h,0) if z in zeros else (h,2) if s+2-z in zeros else None
                assert contact(s,z,h)==want
                checked+=1
        # Count all interior histories ending at h, at either oriented endpoint.
        state=Counter({j:1})
        for i in range(1,h):
            new=Counter()
            for r,n in state.items():
                for b in (0,1):
                    v=2*r-i*(1<<d)*b
                    if 0<v<(i+2)*(1<<d):new[v]+=n
            state=new
        assert len(tab)+len(tabs[M-j])==sum(state.values())
        rows+=len(tab)
    print('case',h,d,'suffix',a,'odd classes',len(tabs),'ends',rows,'missing',sum(not tab for tab in tabs.values()),'complete starts',checked)
    return tabs

def inverse(seed,until):
    # All retained positions have a unique interior successor on the way to P.
    q={seed<<20}
    rows={}
    for a in range(1,until+1):
        i=P-a+1;D=i-1
        q={(z+i*b)//2 for z in q if z not in (1,i+1) for b in (0,1)
             if (z+i*b)%2==0 and 1<=(z+i*b)//2<=D+1}
        if not q:break
        if a>=20:
            rows[a]=sorted(x for x in q if x%2 and x<D)
    return rows

def advance(t,z,m):
    while t<m:
        assert 1<=z<=t+1 and 2*z!=t+2
        t+=1
        z=(2*z-1)%t+1
    return z

def big():
    rows={r:inverse(r,3000) for r in (8,32)}
    for r,tree in rows.items():
        print('seed',r,'last nonempty tree',max(tree),'odd entries',sum(map(len,tree.values())))
        assert advance(T,r,P)==r<<20
    both={a:{r:rows[r].get(a,[]) for r in rows} for a in range(20,1+max(max(t) for t in rows.values()))}
    print('missing', [a for a,z in both.items() if not any(z.values())][:20])
    counts=[]
    for a,targets in both.items():
        D=P-a
        n=0
        for r,xs in targets.items():
            for x in xs:
                assert 1<=x<D and x%2
                assert advance(D,x,P)==r<<20
                n+=1
        assert not (set(targets[8]) & set(targets[32]))
        counts.append(n)
        if a in (20,21,22,23,30,40,100,500,1000,1359,1386):
            print('a',a,'D',D,'number',n,'least for each seed',[(r,min(xs)) for r,xs in targets.items() if xs])
    print('first continuous band',next((20+i-1 for i,x in enumerate(counts) if not x),len(counts)+19))
    print('total checked witnesses',sum(counts))

if __name__=='__main__':
    a=small(14,5,True)
    b=small(32,5)
    assert all(len(a[j])==len(b[j]) for j in a) or all(len(a[j])==len(b[64-j]) for j in a)
    small(46,9)
    big()
