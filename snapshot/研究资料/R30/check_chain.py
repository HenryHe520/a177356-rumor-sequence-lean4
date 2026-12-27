"""Finite cross-checks. All coefficient counts are integer subset-sum counts."""
from functools import lru_cache

@lru_cache(maxsize=128)
def cols(u,x,h):
    q={x:1}
    rows=[(q.get(0,0),q.get(1,0))]
    for m in range(u+1,u+h+1):
        nxt={}
        for y,n in q.items():
            for v in (2*y,2*y-m):
                if 0<=v<=m+1:nxt[v]=nxt.get(v,0)+n
        q=nxt
        rows.append((q.get(0,0),q.get(1,0)))
    return rows

def profile(u,h):
    # Continued positive representative with zero replaced by the layer.
    p=1
    a,b,units=[],[],[]
    for m in range(u+1,u+h+1):
        if 2*p==m:a.append(m)
        if 2*p==m+2:b.append(m)
        p=2*p if 2*p<=m else 2*p-m
        if p==1:units.append(m)
    return a,b,units

def test(u,h):
    L=cols(u,1,h)
    H=cols(u,u+1,h)
    a,b,units=profile(u,h)
    odd=[u+i for i in range(1,h+1) if H[i][1]%2]
    assert odd==units[:1]
    assert all(L[i][1]==H[i][1] for i in range(1,h+1))
    if not units:return 0,0
    v=units[0]
    d=v-u
    l=cols(v,1,h-d)
    r=cols(v,v+1,h-d)
    assert H[d][0]==sum(j<v for j in b)
    assert L[d][0]==sum(j<v for j in a)
    for i in range(h-d+1):
        assert H[d+i][0]-H[d][0]==L[d+i][0]-L[d][0]==l[i][0]+r[i][0]
        if i:assert H[d+i][1]==2*r[i][1]
    if len(units)<2:return 1,0
    w=units[1]
    # Two transfers give a factor of two on the entire future column.
    l2=cols(w,1,u+h-w)
    r2=cols(w,w+1,u+h-w)
    for k in range(u+h-w+1):
        assert H[w-u+k][0]-H[w-u][0]==2*(l2[k][0]+r2[k][0])
    for q,z in enumerate(units,1):
        cut=z-u
        for k in range(cut,h+1):
            assert (H[k][0]+L[k][0]-H[cut][0]-L[cut][0])%(1<<q)==0
    gap=H[w-u][0]-H[d][0]-r[w-v][0]
    parity=all((H[d+i][0]-H[d][0]-r[i][0])%2==0 for i in range(w-v+1))
    assert gap==sum(v<m<w for m in a)
    assert parity==(gap==0)
    return 1,1

def records(t,x,end):
    # Entries of the coefficient polynomial tagged with the greatest code per residue.
    q={x:(1,0)}
    z=x
    units=[]
    changes=[]
    gains=[]
    greedy=0
    pending=False
    for m in range(t+1,end+1):
        old=q.get(0,(0,-1))
        nxt={}
        for y,(n,c) in q.items():
            for b in (0,1):
                r=2*y-b*m
                if 0<=r<=m+1:
                    n0,c0=nxt.get(r,(0,-1))
                    nxt[r]=(n0+n,max(c0,2*c+b))
        q=nxt
        d,z=divmod(2*z,m)
        greedy=2*greedy+d
        cnt,code=q.get(0,(0,-1))
        inc=cnt-old[0]
        record=cnt>0 and code>2*old[1]
        if inc:gains.append((m,inc))
        if record:changes.append((m,inc))
        if z==0:
            assert record and code==greedy
            break
        if z==1:units.append(m);pending=True
        seam=bool(z==2 and units and m>units[-1]+1)
        assert record==(seam and pending)
        assert inc==((1<<(len(units)-1)) if seam else 0)
        if record:pending=False
    return units,changes,gains

def main():
    edges=pairs=0
    for u in range(2,514):
        a,b=test(u,512)
        edges+=a;pairs+=b
    print('512 seeds x 512 steps, first edges:',edges,'consecutive pairs:',pairs)
    for u,h in [(127,1503-127),(1967,6059-1967),(207,1503-207),(15455,55328-15455)]:
        test(u,h)
        print('top',u,'plus, minus, units:',profile(u,h))
    u,v,w=1967,2283,6059
    H=cols(u,u+1,w-u)
    R=cols(v,v+1,w-v)
    gaps=[(m,H[m-u][0]-H[v-u][0]-R[m-v][0]) for m in (2591,2592,4853,4854,w)]
    assert [x[1] for x in gaps]==[0,1,1,2,2]
    print('Endpoint parity counterexample:',gaps)
    for t,x,end in [(126,64,1503),(207,1,1503),(4926,2464,6936),(15455,1,55328),(17242,8622,55328)]:
        a,b,g=records(t,x,end)
        print('seed',t,x,'to',end,'units',a,'records',b,'all positive increments',g)
        if t==126:assert b==[(320,1)] and g==[(320,1),(342,1)]
        if t==4926:assert b==[(5448,1),(6936,2)]
        if t==15455:assert (55328,4) in b
        if t==17242:
            assert b==g==[(24200,1),(33654,2),(55328,4)]
            assert profile(17243,155942-17243)==([155942],[24200,33654,55328],[26523,54223])
    print('PASS adjacent identities, prefix parity, residues and lexical records')
if __name__=='__main__':main()
