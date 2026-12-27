"""Decode each index total from the factor table without a full lookup."""
from one_stats37 import Counter,k,full,invert,here
def read(name):
    for line in (here/name).read_text(encoding='ascii').splitlines()[1:]:
        yield line.split()

def choices(ds):
    a=Counter({0:1})
    for d in ds:
        a+=Counter({x+d:c for x,c in a.items()})
    return a
def main():
    fs=[]
    terms={}
    for mode,s,t,total,o,e,p in read('one_factors37.tsv'):
        s,t,total,o,e,p=map(int,(s,t,total,o,e,p))
        f=(o,e,p)
        assert total==o+e
        if mode=='end':terms[t]=(len(fs),f)
        else:
            assert mode=='join'
            fs.append((f,invert(s,t,f)))
    dk=[abs(k(f)-k(g)) for f,g in fs]
    dp=[abs(f[2]-g[2]) for f,g in fs]
    assert len(fs)==16
    print('deltas cardinality',dk)
    print('deltas index sum',dp)
    for i in range(11):
        w=choices(dk[:i])
        if i==10:assert sorted(w)==list(range(0,sum(dk[:i])+1,2))
        assert sum(w.values())==1<<i
    print('ten-block width',sum(dk[:10]),'multiplicity with max',max(w.values()),'positions',[x for x in w if w[x]==max(w.values())])
    W=sorted(dk[10:])
    assert all(d>sum(dk[:10])+sum(W[:j]) for j,d in enumerate(W))
    for i in range(9):
        assert len(choices(dp[:i]))==1<<i
    P=sorted(dp[8:])
    assert all(d>sum(dp[:8])+sum(P[:j]) for j,d in enumerate(P))
    print('first eight index spread',sum(dp[:8]),'ordered rest',P)
    nk=0
    pmax=0
    kranges=[]
    for row in read('one_stats37.tsv'):
        t,c,n,k1,k2,l,freq,p1,p2,l2,jn=map(int,row)
        j,v=terms[t]
        assert 2**j==n==l2==jn
        kk=k(v)+sum(min(k(x),k(y)) for x,y in fs[:j])
        pp=v[2]+sum(min(x[2],y[2]) for x,y in fs[:j])
        assert pmax<p1==pp and p2==p1+sum(dp[:j])
        pmax=p2
        assert k1==kk and k2==k1+sum(dk[:j])
        q=min(j,10)
        assert l==len(choices(dk[:q]))<<(j-q)
        assert max(choices(dk[:q]).values())==freq
        kranges.append((t,k1,k2))
        nk+=n
    overlaps=[(u,v) for (u,a,b),(v,c,d) in zip(kranges,kranges[1:]) if b>=c]
    assert overlaps==[(6,8)] and nk==528659
    print('overlap k',overlaps,'max index sum',pmax,'verified',nk)

def fingerprints():
    from collections import defaultdict
    coeffs=[(0,0,0,0)]
    cnt=0
    all_pairs={}
    collisions=Counter()
    dk=set()
    pairbit=defaultdict(set)
    for mode,s,t,total,o,e,p in read('one_factors37.tsv'):
        s,t,total,o,e,p=map(int,(s,t,total,o,e,p))
        v=o,e,p
        if mode=='join':
            coeffs=[(a+x,b+y,c+z,m|(r<<cnt)) for a,b,c,m in coeffs
                    for r,(x,y,z) in enumerate([v,invert(s,t,v)])]
            cnt+=1
        else:
            for a,b,c,m in coeffs:
                u=a+o,b+e
                val=c+p
                if u in all_pairs:
                    mask,last=all_pairs[u]
                    collisions[(mask^m,abs(val-last))]+=1
                all_pairs[u]=m,val
                assert val%3 not in pairbit[u]
                pairbit[u].add(val%3)
                dk.add(sum(u))
    assert len(dk)==50105 and len(all_pairs)==520401
    assert max(map(len,pairbit.values()))==2
    assert collisions=={(444,460856):8256,(0,2):2}
    print('distinct k, (o,e), (o,e,sum mod 3)',len(dk),len(all_pairs),sum(map(len,pairbit.values())))
    print('pair collisions by mask, index difference',sorted(collisions.items()))
    byk=defaultdict(list)
    for mode,s,t,total,o,e,p in read('one_factors37.tsv'):
        if mode=='join':
            s,t,total,o,e,p=map(int,(s,t,total,o,e,p))
            if s==0:hist=[(0,0)]
            hist=[(x+y,r+z[2]) for x,r in hist for z in [(o,e,p),invert(s,t,(o,e,p))] for y in [k(z)]]
            if t==54222:break
    for a,b in hist:byk[a].append(b)
    gaps={abs(x-y) for v in byk.values() for x in v for y in v if x!=y}
    gaps|={1,2,3}
    j=1
    while any(d%j==0 for d in gaps):j+=1
    print('k and index sum modulo',j,'distinct absolute gaps',len(gaps))

if __name__=='__main__':
    main()
    fingerprints()
