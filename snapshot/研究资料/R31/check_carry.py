"""Independent finite checks for R31, using only the Python standard library."""
from itertools import product
from collections import Counter

def coefficient(t,x,h):
    # Count by weighted residual via both possible terms of each factor.
    states={x:1}
    for m in range(t+1,t+h+1):
        out={}
        for y,k in states.items():
            for z in (2*y,2*y-m):
                if 0<=z<=m+1:
                    out[z]=out.get(z,0)+k
        states=out
    return states.get(0,0)

def trajectory(t,limit):
    x=1
    v=t
    contacts=[]
    edges=[]
    for m in range(t+1,limit+1):
        if 2*x==m:
            return edges,m
        if 2*x==m+2:
            contacts.append(m)
        x=2*x%m
        if x==1:
            edges.append((v,m,contacts))
            contacts=[]
            v=m
    return edges,None

def check_edge(u,v,contacts):
    c=len(contacts)
    assert c==coefficient(u,u+1,v-u) and coefficient(u,1,v-u)==0
    g=(u+2).bit_length()-2
    assert v-u>=1+g*(c+1)
    # Restart immediately before each non-forced landing on 2.
    x=u
    cells=[]
    for event in contacts+[v]:
        y=1
        code=0
        for n in range(x+1,event+1):
            bit,y=divmod(2*y,n)
            code=2*code+bit
        h=event-x
        assert h>=2 and y==(1 if event==v else 2)
        assert (x+3)*code<2**h<=(x+h+2)*code
        assert h>=x.bit_length()
        cells.append((x,h))
        x=event-y+1
    assert x==v and len(cells)==1+c
    for (t,h),(s,k) in zip(cells,cells[1:]):
        assert t+h<=s+1
        assert (t+3)*(s+3)<(s+k-t)*2**max(h,k)

def check_real():
    seen=set()
    freq=Counter()
    lengths=Counter()
    for t in range(16,2049):
        if t%16 not in (11,15):continue
        edges,_=trajectory(t,16384)
        lengths[len(edges)]+=1
        for u,v,contacts in edges:
            if u in seen:continue
            seen.add(u)
            check_edge(u,v,contacts)
            freq[len(contacts)]+=1
    print('Eligible starts through 2048; horizon 16384. Edge counts per seed:',dict(sorted(lengths.items())))
    print('Distinct complete edges by number of mirror hits:',dict(sorted(freq.items())))
    for t in [75,127,207,17243]:
        edges,death=trajectory(t,200000)
        mass=0
        for j,(u,v,hits) in enumerate(edges):
            check_edge(u,v,hits)
            mass+=2**j*len(hits)
            assert coefficient(t,1,v-t)+coefficient(t,t+1,v-t)==mass
        print('start',t,'digits',[len(z) for _,_,z in edges],
              'mass',mass,'modulus',2**len(edges),'death',death)
        assert death is not None

def carry_examples():
    for q in [1,3,7,15,31]:
        L=q.bit_length()
        d=1
        c=[]
        for i in range(120):
            v=int(i%L==0)
            c.append(v)
            assert (d+q*v)%2==0
            d=(d+q*v)//2
            assert d>=1
        assert d==1 and L*sum(c)==120
        S=sum(2**i*x for i,x in enumerate(c))
        assert q*S+1==2**120*d
    print('Sharp order 1/L: q=1,3,7,15,31; periodic 120-step checks passed')
    def D(i):return 1+int(i>=2 and i&(i-1)==0)
    digits=[2*D(i+1)-D(i) for i in range(256)]
    assert min(digits)==0 and max(digits)==3
    assert sum(2**i*x for i,x in enumerate(digits))==2**256*D(256)-1
    print('Aperiodic abstract limit -1, first 20:',digits[:20])
    checked=0
    for c in product(range(4),repeat=7):
        M=sum(x<<i for i,x in enumerate(c))
        for q in [1,3,5,7,9]:
            d0=(-q*M)%128 or 128
            d=d0
            z=s=0
            for n,x in enumerate(c,1):
                assert (d+q*x)%2==0
                d=(d+q*x)//2
                s+=x
                z+=x==0
                assert d>=1 and 2**n*d<=d0*2**(q.bit_length()*s)
                assert n+z+2*d<=q*s+2*d0
                assert d<=d0+q*max(c[:n])
                checked+=1
            assert 128*d==d0+q*M
    print('Finite carry inequalities:',checked,'prefixes')

def windows():
    for m,K in ((1024,6),(2048,8),(4096,16),(8192,32),(16384,64)):
        N=2**m
        a=(m-1).bit_length()
        B=3*K*m+1
        C=(8*K+7).bit_length()
        d=2*m-a-C
        H=3*m-3*a-3*C
        Q=2**d//(2*N)-1
        ok=(2**d*(B+d)<N*N and (N+B+d)*(Q+1)<2**d and
            2*(N+B+d)<m*m*Q and (B*B+2*B)*2**(H-d)<=N)
        print('window m,K,d,H,valid:',m,K,d,H,ok)
        assert ok

if __name__=='__main__':
    carry_examples()
    check_real()
    windows()
    print('PASS carry, mixed endpoints and coefficient checks')
