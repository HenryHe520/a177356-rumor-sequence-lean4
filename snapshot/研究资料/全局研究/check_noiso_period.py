from math import lcm

def iso(v,k):
    t=v^(v>>1)
    return t & (t>>1) & ((1<<(k-2))-1)==0

def box(k,m):
    n=1<<k
    scale=8*lcm(*range(1,m))
    span=scale*9//8
    ok=[iso(u,k) for u in range(n)]
    good=[u for u in range(n) if ok[u]]
    def visit(a,lo,hi):
        j=len(a)
        if j==m:
            return True
        # cell at j
        bl=max((v*scale+(j-i)*lo-span+scale-1)//scale for i,v in enumerate(a))
        bh=min((v*scale+(j-i)*hi+span)//scale for i,v in enumerate(a))
        for b in range(bl,bh+1):
            if not ok[b%n]:continue
            l,r=lo,hi
            for i,v in enumerate(a):
                l=max(l,((b-v)*scale-span)//(j-i))
                r=min(r,((b-v)*scale+span)//(j-i))
            if l<=r:
                a.append(b)
                if visit(a,l,r):return True
                a.pop()
        return False
    return [d for d in range(n) if any(visit([b],d*scale,(d+1)*scale) for b in good)]
def cyclic(T,k):
    n=1<<k
    A=set(T)
    def loop(x):
        seen=set()
        work=[x]
        while work:
            v=work.pop()
            if v in seen: continue
            seen.add(v)
            for w in ((2*v)%n,(2*v+1)%n):
                if w==x: return True
                if w in A:work.append(w)
        return False
    return [x for x in T if loop(x)]


def endpoints(k,m):
    # Independent vertex test. Units are 1/2^k and boxes are enlarged by 1/16.
    n=1<<k
    good=[s for s in range(n) if '010' not in format(s,f'0{k}b') and
          '101' not in format(s,f'0{k}b')]
    def feasible(v,w):
        # slope v/w, test lower endpoints of all the allowed starting arcs
        M=16*w
        eps=w
        flags=[s in good for s in range(n)]
        def valid(a):
            b,r=divmod(a,M)
            return (flags[b%n] or (r<=eps and flags[(b-1)%n]) or
                    (r>=M-eps and flags[(b+1)%n]))
        # At an accepted slope the intersection may have a single point.
        return any(all(valid(M*s-eps+(j-i)*v*16) for j in range(m))
                   for i in range(m) for s in good)
    hits=[]
    for d in range(n):
        candidates={(d,1),(d+1,1)}
        for step in range(1,m):
            for t in range(-1,step+2):
                for u in (-9,9):
                    a=8*t+u
                    if 0<=a<=8*step:
                        candidates.add((8*step*d+a,8*step))
        if any(feasible(v,w) for v,w in sorted(candidates)):hits.append(d)
    return hits

if __name__=="__main__":
    T=box(6,10)
    assert T==endpoints(6,10)
    A=cyclic(T,6)
    edges=[(v,w) for v in A for w in (2*v%64,(2*v+1)%64) if w in A]
    assert edges==[(0,0),(12,25),(21,42),(25,51),(38,12),(42,21),(51,38),(63,63)]
    print("Exact feasible cells, two independent tests:",len(T),T)
    print("Cyclic vertices:",A)
    print("Edges among cyclic vertices:",edges)
    for g in (3,5):
        print("Denominator",g,"cells:",[64*a//g for a in range(1,g)])
