"""Independent finite checks of R38. No external dependencies."""
from collections import defaultdict
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
def run(t,x,h):
    for m in range(t+1,t+h+1):x=2*x%m
    return x
def moment(c):
    return sum(i*(c&(1<<i)) for i in range(c.bit_length()))
def trailing(c):return (c^(c+1)).bit_length()-1
def admissible(u,x):
    h=u.bit_length()-1;B=1<<h
    g=u+h+2-B
    p=B*(x-1)
    q=p//u
    for c in (q,q-1):
        if 0<=c<B and p==(u+h)*c-moment(c):
            if g>=3*(1<<trailing(c)):return c
    return None
def backwards(t,h,r):
    s={r}
    for m in range(t+h,t,-1):
        s={a//2 for y in s for a in (y,y+m) if not a%2 and 0<a//2<m-1}
    return s
def test_short():
    E={}
    checks=miss=matches=cases=0
    invalid=[]
    for u in range(5,4096):
        E={2*x%u:t for x,t in sorted(E.items(),key=lambda v:-v[1]) if 2*x%u}
        if u%2==0:continue
        h=u.bit_length()-1; B=1<<h;g=u+h+2-B
        s=backwards(u,h,B)
        assert 1 in s
        if u<1024:
            assert s=={x for x in range(1,u) if run(u,x,h)==B}
        raw=set()
        for c in range(B):
            x,rem=divmod((u+h)*c-moment(c),B)
            x+=1
            if rem or x>=u:continue
            valid=g>=3*(1<<trailing(c))
            if not valid:
                miss+=1
                assert g&(g-1)==0
                if x in E:invalid.append((u,E[x],x,c,run(u,x,h)))
            else:
                assert x in s
                raw.add(x)
        assert s==raw
        for x in E:
            checks+=1
            assert (x in s)==(admissible(u,x)!=None)
        cases+=1
        matches+=bool(E.keys()&s)
        if u==2547:
            assert not E.keys()&s and E[956]==2461
            assert run(2461,1,86)==956 and run(u,956,3)==0
        E[1]=u
    print('odd seeds',cases,'actual occupied states checked',checks,'early joins',matches)
    print('formal invalid words',miss,'with old occupancy',len(invalid),'first',invalid[:3])
    assert (2547,2461,956,767,0) in invalid

def test_cube():
    n=good=small=0
    for h in (1,3,11):
        B=1<<h
        ind=[i for i in range(1,h+1) if (h-i)%(1<<i)==0]
        for a in range(4,10):
            t=B*a-h
            assert t>=3*B
            images=defaultdict(list)
            for x in range(1,t):
                r=run(t,x,h)
                if r:images[r].append(x)
            for r,v in images.items():
                n+=1
                assert len(v)>=1<<(len(ind)-1)
                if r+3*B<=t+h+2:
                    good+=1
                    assert len(v)>=1<<len(ind)
                else:small+=1
    print('nonzero fibres',n,'with full gap',good,'near boundary',small)
def samples():
    rows=(here/'profiles.tsv').read_text(encoding='ascii').splitlines()[1:]
    records=[list(map(int,line.split()[-4:])) for line in
             (here/'records.log').read_text(encoding='utf-8-sig').splitlines() if line.startswith('record ')]
    F={u:f for u,f,m,d in records}
    n=0
    for line in rows:
        u,m,total,k,z,r,mass,b,death=map(int,line.split())
        assert m<=F[u] and b==0
        if m==F[u]:
            assert run(u,1,m-u)==r
            if u>=69:assert total==1 and z==mass
            if u<=(5311 if '--deep' in sys.argv else 3801):
                assert len(backwards(u,m-u,r))==mass
            n+=1
    print('deadline states',n,'earliest',7 if '--deep' in sys.argv else 6,'reverse basin counts checked by direct inversion')
if __name__=='__main__':
    test_short()
    test_cube()
    samples()
    print('PASS')
