"""Exact finite checks. The estimates as h tends to infinity need the proofs."""
import ctypes as ct
from math import exp
import sys
from route import compile_local


def W(x):
    return sum(i*(x & (1<<i)) for i in range(x.bit_length()))


def direct(h):
    n=1<<h
    bins=[0]*n
    good=0
    for s in range(n,2*n):
        for y in range(1,s-h+1):
            good+=1
            z=y
            for m in range(s-h+1,s+1):
                z=(z*2)%m
                if not z:
                    break
            if m==s and z<=1:
                assert s%2==z
                bins[s-n]+=1
    return bins,good


def verify_subtrees(h):
    """Independently check the decomposition and the covariance shifts."""
    n=1<<h
    ww=[W(x) for x in range(n)]
    tests=0
    for r in [0,1]:
        step=2<<r
        for b in range(1,h//2+1):
            B=1<<b
            l=h-b
            if l<2:
                continue
            L=1<<l
            hist=[0]*n
            hist0=[0]*(n//2)
            seeds=[[] for _ in range(L)]
            for x in range(1,n,step):
                s=(ww[x]-r)*pow(x,-1,n)%n
                hist[s]+=1
                if x<n//2:
                    hist0[s%(n//2)]+=1
                if x<L:
                    seeds[s%L].append(x)
            for s0,us in enumerate(seeds):
                R=[0]*B
                for x in range(B):
                    v=((s0-l)*x-ww[x])%B
                    R[v]+=1
                    if x<B//2:
                        R[v]-=1
                        R[v^(B//2)]-=1
                ds=[(ww[x]-s0*x-r)//L for x in us]
                sq=0
                for t in range(B):
                    s=s0+L*t
                    D=sum(R[(d-x*t)%B] for x,d in zip(us,ds))
                    assert D==hist[s]-hist0[s%(n//2)]
                    sq+=D*D
                    tests+=1
                cov=0
                for x,d in zip(us,ds):
                    for y,e in zip(us,ds):
                        a=y*pow(x,-1,B)%B
                        cov+=sum(R[w]*R[(a*w+e-a*d)%B] for w in range(B))
                assert sq==cov
    return tests


def main(top):
    assert 10<=top<=28
    tests=sum(verify_subtrees(h) for h in range(3,13))
    print('conditional increment and translated pair checks through h=12',tests)
    total=0
    with compile_local('check_endpoint_law') as lib:
        bp=ct.POINTER(ct.c_uint16)
        lib.count_endpoints.argtypes=[ct.c_uint32,bp]
        lib.endpoint_histogram.argtypes=[ct.c_uint32,bp,ct.POINTER(ct.c_uint64)]
        print('h r J_r hJ_r/N max_B E[B|positive]/h H*LaplaceGap(4) h*P(B>=h)')
        for h in range(2,top+1):
            n=1<<h
            bins=(ct.c_uint16*n)()
            assert lib.count_endpoints(h,bins)==0
            if h<=10:
                ref,c=direct(h)
                total+=c
                assert ref==list(bins)
            hist=(ct.c_uint64*(2<<16))()
            assert lib.endpoint_histogram(h,bins,hist)==0
            del bins
            for r in [0,1]:
                items=[(k,hist[(r<<16)+k]) for k in range(1,1<<16) if hist[(r<<16)+k]]
                J=sum(c for k,c in items)
                assert J+hist[r<<16]==n//2 and sum(k*c for k,c in items)==n//2
                lap=sum(c*(1-exp(-4*k/h)) for k,c in items)*h/n
                tail=sum(c for k,c in items if k>=h)*h/n
                print(h,r,J,f'{h*J/n:.8f}',items[-1][0],f'{n/(2*J*h):.8f}',f'{lap:.8f}',f'{tail:.8f}',flush=True)
    print('direct recurrence comparisons through h=10',total)
    print('asymptotic prediction for r=0: 2 1/4 1 2exp(-4)')
    print('asymptotic prediction for r=1: 1 1/2 2/3 exp(-2)')


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 26)
