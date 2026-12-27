"""Independent integer checks, and short-window tests in double precision."""
from collections import Counter
from itertools import product
import sys
import numpy as np
from check_center_average import kernel


def digits():
    trans = classes = checks = 0
    for h in range(2, 8):
        q = 1 << h
        for m in range(1, 2*q, 2):
            pos, neg, seen = Counter(), Counter(), Counter()
            d = (m+1)//2
            for s in product((-1, 0, 1), repeat=h):
                L = sum(x*(m-i)*(1<<i) for i,x in enumerate(s))
                wt = 1 << s.count(0)
                if s[-2:] == (1, 0):
                    pos[L] += wt
                    trans += 1
                if s[-2:] == (-1, 1):
                    neg[L+q//2] += 2*wt
                if (d-L)%q == 0:
                    seen[((d-L)//q)%q] += 1
                    checks += 1
                    D = sum(x<<i for i,x in enumerate(s))
                    W = sum(i*x*(1<<i) for i,x in enumerate(s))
                    assert m == ((-1-2*W)*pow(1-2*D,-1,2*q))%(2*q)
            assert pos == neg
            # Difference spacing bound, before applying any averaging estimates.
            z = 1+2*sum(min((m*x)%(q*q),(-m*x)%(q*q)) <= 2*h*q
                        for x in range(1,2*q+1))
            if 2*h<q:
                assert max(seen.values(),default=0) <= z
                classes += len(seen)
    print('Exact switches, center residues, occupied classes',trans,checks,classes,flush=True)


def paths():
    cnt = 0
    for p in (5, 8, 19, 31):
        h=6
        for k in range(-p-1,p+2):
            if not k: continue
            cur = Counter({k:1})
            for i in range(1,h+1):
                n=p+i
                nxt=Counter()
                for x,mass in cur.items():
                    for y,w in ((2*x,2),(2*x+n,1),(2*x-n,1)):
                        if abs(y)<=n+1: nxt[y]+=w*mass
                assert sum(max(n-abs(y),0)*v for y,v in nxt.items()) == 2*sum(
                    (n-abs(x))*v for x,v in cur.items())
                nxt.pop(0,None)
                cur=nxt
            direct=Counter()
            for s in product((-1,0,1),repeat=h):
                z=k
                for j,x in enumerate(s,1):
                    z=2*z+(p+j)*x
                    if abs(z)>p+j+1 or not z: break
                else:
                    direct[z]+=1<<s.count(0)
                cnt+=1
            assert cur==direct
    print('Exact paths compared after deletion at zero',cnt,flush=True)


def propagate(a,b,n,kill):
    b[:n+2:2]=a[:(n+3)//2]
    b[1:n+2:2]=0
    lo=n//2
    hi=n-lo
    b[n%2:n+1:2]+=0.5*(a[lo::-1]+a[hi:n+1])
    flux=b[0]
    if kill: b[0]=0.
    return flux


def verify_kernel():
    checks=0
    for p in (1,2,5,9,20,63,128):
        a,b=np.ones(p+13),np.zeros(p+13)
        for j in range(1,9):
            n=p+j
            propagate(a,b,n,False)
            row=kernel(j,n)
            assert all(b[x]*(1<<j)==row[x%(1<<j)] for x in range(n+2))
            checks+=n+2
            a,b=b,a
    print('Exact dyadic values checked against word-pair kernel',checks,flush=True)


def centers(H):
    N=1<<H
    span=H*6
    print('H start layers mean_long max_long mean_abs_diff max_abs_diff argmax K_short K_long')
    for offset in (-span,0,3*N//8):
        left=N+offset
        right=left+span
        a,b=np.ones(right+2),np.empty(right+2)
        long={}
        for n in range(left-12*H+1,right):
            propagate(a,b,n,False)
            a,b=b,a
            if n>=left and n%2: long[n]=a[(n+1)//2]
        rows=[]
        for u in range(left,right,H):
            a.fill(1)
            for n in range(u-2*H+1,u+H):
                propagate(a,b,n,False)
                a,b=b,a
                if n>=u and n%2:
                    v=a[(n+1)//2]
                    rows.append((abs(v-long[n]),n,v,long[n]))
        d,m,x,y=max(rows)
        print(H,left,len(rows),*(f'{z:.9g}' for z in (
            np.mean(list(long.values())),max(long.values()),np.mean([r[0] for r in rows]),
            d,m,x,y)),flush=True)


def killed(H):
    N=1<<H
    end=N+H*24
    print('H initial_pair mean_TV_at_4H mean_TV_at_12H mean_TV_at_20H total_zero_flux final_triangle')
    for k in [1,N//3,N//2,N-1]:
        a,b=np.zeros(end+2),np.zeros(end+2)
        a[k]=.5
        # Control starts with constant unit weights except at zero.
        c,e=np.ones(end+2)/N,np.zeros(end+2)
        c[0]=0
        flux=0.
        ds=[]
        for n in range(N+1,end+1):
            flux+=propagate(a,b,n,True)
            propagate(c,e,n,True)
            a,b=b,a
            c,e=e,c
            if any(N+H*j < n <= N+H*(j+1) for j in [4,12,20]) or n==end:
                w=2.*(1.-np.arange(1,n)/n)
                ua=(w*a[1:n]).sum()
                uc=(w*c[1:n]).sum()
                if n!=end:
                    ds.append(2.*np.abs(a[1:n+2]-(ua/uc)*c[1:n+2]).sum())
        print(H,k,*(f'{z:.9g}' for z in (*np.mean(np.array(ds).reshape(3,-1),axis=1),flux,ua)),flush=True)


if __name__=='__main__':
    digits()
    paths()
    verify_kernel()
    print('Following tables use floating point. Short depth 2H..3H-1, long depth 12H..18H-1.')
    print('TV columns are L1 sums, matching triangle mass, with the stated H-step averaging windows.')
    for H in range(10,int(sys.argv[1])+1,2):
        centers(H)
        killed(H)
