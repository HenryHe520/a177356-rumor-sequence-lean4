"""Integer checks for the local coverage and minor arguments. No dependencies."""
from itertools import combinations
from random import Random
from collections import Counter


def val(x):
    return (x & -x).bit_length()-1 if x else 10**12


def det(a):
    if not a:
        return 1
    return sum((-1)**i * v * det([r[:i]+r[i+1:] for r in a[1:]])
               for i, v in enumerate(a[0]) if v)


def minors():
    rng = Random(299)
    s, n, j = 16, 6, 2
    B = 4*n*(s+1)+20*4
    P = (2*j+1)*B
    st = Counter()
    for trial in range(64):
        xs = [rng.randrange(2000), rng.randrange(9000,11000)]
        fs = [1+sum(1<<rng.randrange(1,P+50) for _ in range(s))
              for _ in range(j)]
        gs = [((1+rng.randrange(100))<<P)-x*f for x,f in zip(xs,fs)]
        # In the second family the first exact relation involves both columns.
        mixed = trial % 2
        t0 = rng.randrange(4,320)
        if mixed:
            gs[0] -= ((xs[0]+t0)*fs[1]+gs[1])<<t0
        u = [fs[0],gs[0],fs[1],gs[1]]

        def row(x,L):
            out = [0]*4
            for b,d in L:
                out[2*b] += (x+d)<<d
                out[2*b+1] += 1<<d
            return out

        def value(v):
            return sum(a*b for a,b in zip(v,u))

        data=[]
        for a in range(10):
            x = xs[a%2]
            L = [(a%2,0)]
            if a%2==0 and mixed:
                L.append((1,t0))
            if a%2==0 and a%4==0:
                L.append((1,xs[1]-x))
            for _ in range(rng.randrange(1,4)):
                L.append((rng.randrange(j),P+rng.randrange(80000)))
            assert len(L)<=n and val(value(row(x,L)))>=P
            data.append((x,L,row(x,L)))
        mu,rows,cols=0,(),()
        for r in range(1,5):
            w,I,J=min((val(det([[data[i][2][b] for b in J] for i in I])),I,J)
                      for I in combinations(range(len(data)),r)
                      for J in combinations(range(4),r))
            if w>=mu+B:
                break
            mu,rows,cols=w,I,J
        assert mu+B<=P
        shifts = {0}
        for i in rows:
            shifts = {e+d for e in shifts for b,d in data[i][1]}
        D = 400*(len(rows)+1)
        seen={}
        for x,L,v in data:
            tags={i for i,(_,d) in enumerate(L) if d==0}
            for _ in L:
                tags |= {i for i,(_,d) in enumerate(L) if any(
                    abs(d+e-L[k][1]-f)<=D for k in tags for e in shifts for f in shifts)}
            pat=tuple(sorted(L[i] for i in tags))
            z=row(x,pat)
            for col in combinations(range(4),len(rows)+1):
                A=[[data[i][2][b] for b in col] for i in rows]
                A.append([z[b] for b in col])
                assert val(det(A))>=mu+B
                st["augmented"]+=1
            assert val(value(z))>=B
            assert val(sum(fs[b]<<d for b,d in pat))<n*(s+1)
            assert seen.setdefault(pat,x)==x
            st["rows"]+=1
            st["proper"]+=int(len(pat)<len(L))
        st["families"]+=1
    print("minors",dict(st))


def cover(A,H):
    A=sorted(A)
    return 2*H+sum(min(b-a,2*H) for a,b in zip(A,A[1:])) if A else 0


def synthetic():
    rng=Random(2991)
    st=Counter()
    for _ in range(2000):
        t=3000
        A={rng.randrange(1,60000) for _ in range(rng.randrange(2,10))}
        groups=[{500*j,500*j+260} | {500*j+rng.randrange(1,260)
                for _ in range(rng.randrange(10,25))} for j in range(rng.randrange(1,5))]
        B=sorted(set.union(*groups))
        T=sum((t+a-b+2*(b==0))<<(a+b) for a in A for b in B)
        D=sum(t+a-b+2*(b==0) for a in A for b in B).bit_length()
        assert D<=30
        parts=[]
        for a,j in sorted(((a,j) for a in A for j in range(len(groups))),
                          key=lambda v:v[0]+min(groups[v[1]])):
            x=a+min(groups[j])
            if not parts or x>parts[-1][1]+D:
                parts.append([x,x,[]])
            parts[-1][1]=max(parts[-1][1],a+max(groups[j]))
            parts[-1][2].append((a,j))
        bits=[]
        H=10*len(A)*len(groups)*(260+D)
        loss=0
        for x,y,pairs in parts:
            total=0
            for a,j in pairs:
                b0=min(groups[j])
                f=sum(1<<(b-b0) for b in groups[j])
                g=sum((t-b0-b+2*(b==0))<<(b-b0) for b in groups[j])
                d=a+b0-x
                total+=((x+d)*f+g)<<d
            assert total>0 and total==((T>>x)&((1<<(y+D-x+1))-1))
            lo,hi=x+val(total),x+total.bit_length()-1
            assert x<=lo<=hi and y<=hi<=y+D and hi-lo<=2*H
            bits.extend((lo,hi))
            loss+=lo-x
            st["parts"]+=1
            st["overlap"]+=int(len(pairs)>1)
        assert cover(bits,H)>=cover(A,H)+260-loss
        st["identities"]+=1
        st["gain"]+=int(cover(bits,H)>cover(A,H))
    print("coverage",dict(st))


def exact():
    st=Counter()
    for n in range(8,4097):
        stack=[(n,n,(),())]
        while stack:
            i,r,A,cuts=stack.pop()
            if i-n>=300:
                continue
            i+=1
            r*=2
            if r<=i+1:
                stack.append((i,r,A+(i,),cuts+(((i,i+2-r),) if r>=i else ())))
            if r>i:
                stack.append((i,r-i,A,cuts))
            if r!=i:
                continue
            st["representations"]+=1
            for j,delta in cuts:
                X={j-a for a in A if a<=j}
                Y={i-a for a in A if a>j}|{0}
                t,h=i-j,j-n+1
                raw=sum((t+a-b+2*(b==0)-delta*(a==0))<<(a+b) for a in X for b in Y)
                assert raw+sum(1<<(h+b) for b in Y)==sum(delta<<(t+a) for a in X)
                assert max(b-a for a,b in zip((n,)+A,A+(i,)))<=t+2
                st["cuts"]+=1
                st["h_gt_t"]+=int(h>t)
    print("finite representations",dict(st))


if __name__=="__main__":
    minors()
    synthetic()
    exact()
