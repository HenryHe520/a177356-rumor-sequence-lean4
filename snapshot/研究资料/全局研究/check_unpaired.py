"""Direct comparison with ordinary forward remainders, including zero input."""
from collections import Counter
from construct_window_controls import weight

def descend(h,j):
    r=j
    x=0
    for i in range(h-1,1,-1):
        if r==i//2:
            return x+(1<<i)-2,i|1
        b,r=divmod(2*r,i)
        x|=b<<i
        assert 1<=r<=i-2
    raise AssertionError

def direct(h,Q):
    R=1<<h
    M=Q*R
    t=M-h
    rows=[]
    hits={}
    for r in range(t):
        v=r
        x=0
        first=t if not r else None
        for i in range(t+1,M+1):
            b,v=divmod(2*v,i)
            x=x*2+b
            if not v and first is None:first=i
        rows.append((v,x))
        if first is not None:hits[r]=first
    singles={}
    for r,(v,x) in enumerate(rows):
        rr=r-Q if x&1 else r+Q
        if not 0<=rr<t or rows[rr]!=(v,x^1):
            singles[r]=(v,x)
    E={r for r,(v,x) in enumerate(rows) if v==M-6}
    expect={}
    for j in range(1,h-1):
        x,L=descend(h,j)
        assert weight(x)<j*R<=weight(x+2)
        assert weight(x)==j*R+2-2**L
        expect[Q*(x+1)-j]=M+2-(1<<L),x
    if Q>=2:
        for d in (2,3):
            expect[t-Q+d-2]=M+2-(4-d)*R,R-2
    assert singles==expect,(h,Q,singles,expect)
    assert E=={r for r,(v,x) in singles.items() if v==M-6}
    assert len(E)==sum((3*a+weight(a))%(R//8)==0 for a in range(R//8))
    assert len(hits)==len(E)*4
    claim=set()
    for r in E:
        a,b,c,d=r+Q,r+2*Q,t-5*Q+2-r,t-4*Q+2-r
        assert hits[a]==M-2 and hits[b]==hits[d]==M and hits[c]<=M-4
        claim.update((a,b,c,d))
    assert set(hits)==claim
    return t,len(singles),len(hits)

def run():
    common=Counter()
    for h in range(5,18):
        out=[]
        for Q in [1,2,3,5,11] if h<=13 else [1,2,3]:
            t,s,z=direct(h,Q)
            out.append((Q,t,s,z))
            common.update(runs=1,starts=t,singles=s,hits=z,steps=t*h)
        print(h,'(Q,starts,singles,zeros)',out)
    print(dict(common))
if __name__=='__main__':run()
