"""Integer checks for paired windows, digit flips and the finite inverse estimate."""
from random import Random
from collections import Counter

def paired_faces(w):
    return [p for p in (0, 1) if all(w[i] != w[i+1] for i in range(p,len(w)-1,2))]

def check_flips():
    # Frequency 2^k times an odd part. Case s=t uses only the second bit.
    for t in range(-9,10):
        for a in range(-8,9):
            for q in range(-12,13):
                if not q:
                    continue
                v=(q&-q).bit_length()-1
                for k in range(18):
                    s=t+k
                    if (s+a)%2==0:
                        delta=s+a-1 if k else s+a+1
                        assert delta%2
                    else:
                        u=s+v
                        assert (u+a-v)%2 and (q//2**v)%2
    print("flip valuations OK")

def weights(h):
    w=[0]
    for b in range(h):
        w+=[x+(b<<b) for x in w]
    return w

def check_cells():
    # Exact truncated images F_{lambda+p}(v) of every fine input cell.
    # Check every desired dyadic target of depth b under both signs.
    checks=0
    for k in range(4,8):
        n=1<<k
        for lam in (n,n+2,-n,-n-2,-2*n+1):
            for h in range(1,6):
                p=h+k+5
                mod=1<<p
                vals=[(lam+p)*i-w for i,w in enumerate(weights(p))]
                if lam<0:
                    assert all(x>y for x,y in zip(vals,vals[1:]))
                    # Each strict gap contains grid values from a single nonterminal
                    # split, at most twice the largest multiplicity at its depth.
                    bad=Counter()
                    for j in range(1,p+1):
                        w=weights(j)
                        counts_j=Counter(((lam+j)*u-z)%(1<<j) for u,z in enumerate(w))
                        gap=Counter()
                        for u in range(1,1<<j,2):
                            a=(lam+j)*u-w[u]
                            for r in (1,2):
                                gap[(a+r)%(1<<j)]+=1
                        assert max(gap.values())<=2*max(counts_j.values())
                        for y0 in range(1<<h):
                            Y=(2*y0+1)<<(p-h-1)
                            v=Y>>(p-j)
                            # The open gap is (F,F+2) at depth j.
                            cand=counts_j[v%(1<<j)]+counts_j[(v-1)%(1<<j)]
                            bad[y0]+=cand
                        checks+=1
                    for d in range(min(k-1,3)+1):
                        for prefix in range(1<<d):
                            left=prefix<<(p-d)
                            right=(prefix+1)<<(p-d)
                            for y0 in range(1<<h):
                                Y=(2*y0+1)<<(p-h-1)
                                delta=mod>>(h+2)
                                # Number of integral lifts in the complete image span.
                                hi=vals[left]
                                lo=hi+((lam+d+2)<<(p-d))
                                expected=(hi-Y)//mod-(lo-1-Y)//mod
                                hit=set()
                                for a in vals[left:right]:
                                    if min((a-Y)%mod,(Y-a)%mod)<=delta:
                                        hit.add((a-Y+mod//2)//mod)
                                assert len(hit)>=expected-bad[y0]
                else:
                    for d in range(min(k-1,3)+1):
                        for prefix in range(1<<d):
                            left=prefix<<(p-d)
                            right=(prefix+1)<<(p-d)
                            pre={x%(1<<p)>>(p-h) for x in vals[left:right]}
                            assert len(pre)==1<<h
                checks+=1
    print("finite inverse checks OK",checks)

def window_samples():
    rng=Random(177356)
    for n,B,left,right,cap in [(16,1,2,2,4000),(32,2,2,3,8000),(43,2,3,2,200000),
                       (64,2,3,3,30000),(98,1,3,3,6000),(128,1,3,4,16000),(256,1,4,4,60000)]:
        M=1<<n
        K=n.bit_length()-1
        S=M-B*n-n//2
        T=M+B*n+right
        for trial in range(1,cap+1):
            z0=rng.randrange(3,S)
            z=z0
            p=0
            groups=[]
            ok=True
            for i in range(-B,B+1):
                u=M+i*n-left
                w=[]
                for step in range(p+1,u-S+1):
                    z=(2*z)%(S+step)
                    if z<=2:
                        ok=False
                        break
                if not ok:break
                for j in range(left+right+1):
                    m=u+j
                    if j:
                        b,z=divmod(2*z,m)
                        w.append(b)
                    if z<=2 or 6*(K+2)**2*min(z,m+2-z)<m*((K+2)**2-6):
                        ok=False
                        break
                if not ok or not paired_faces(w):
                    ok=False
                    break
                groups.append("".join(str(b) for b in w))
                p=m-S
            if not ok:
                continue
            assert p==T-S and len(groups)==2*B+1
            # Independent backward check from the true endpoint using the whole word.
            x=z0
            V=0
            W=0
            for j in range(1,T-S+1):
                b=int(2*x>=S+j)
                x=2*x-b*(S+j)
                assert 2<x<S+j
                V=V*2+b
                W=W*2+j*b
            assert x==z and (z0<<(T-S))==S*V+W+z
            for r,i in enumerate(range(-B,B+1)):
                d=T-(M+i*n+right)
                assert int(groups[r],2)==((V>>d)&((1<<(left+right))-1))
            print("n",n,"B",B,"left",left,"right",right,"trial",trial,"z",z0,"windows",*groups)
            break
        else:
            raise ValueError(n)

if __name__=="__main__":
    check_flips()
    window_samples()
    check_cells()
