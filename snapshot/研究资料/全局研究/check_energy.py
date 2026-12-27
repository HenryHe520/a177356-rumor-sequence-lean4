"""Exact count and algebra checks. The large table alone uses floating point."""
import ctypes as ct
from collections import Counter
from route import compile_local
import sys

def advance(a,n):
    # new layer n, input tracks 0,...,n, scale is multiplied by two
    return [(0 if k%2 else 2*a[k//2])+
            (0 if (n-k)%2 else a[abs(n-k)//2]+a[(n+k)//2])
            for k in range(n+2)]

def stats(a,n):
    m=2*sum(a[:n+1])-a[0]
    e=n*a[0]+2*sum((n-k)*a[k] for k in range(1,n))
    return m,e

def saw(j,k,n):
    if k==0: return -n
    if k==n: return n
    v=(k<<j)%n
    return 2*v-n if v else 0

def diff(a,n,j,den):
    return sum((1 if k==0 else 2)*a[k]*saw(j,k,den) for k in range(n+1))-den*a[0]

def check():
    cnt=cnt2=cnt3=0
    for t in range(17):
        for period in (False,True):
            p=Counter({0:1})
            a=[1]+[int(period)]*(t+1)
            for h in range(48):
                n=t+h
                m,e=stats(a,n)
                if n:
                    assert n*a[0]<=e and n*m<=3*e
                    if t:
                        assert e*(t+1)*(t+2)<=n*(n+1)*(n+2)*(t if period else 1)*2**h
                    else:
                        assert e*6<=n*(n+1)*(n+2)*2**h
                if h<=12:
                    for k,v in enumerate(a):
                        assert v==sum(j*p[(x+k)%2**h if period else x+k] for x,j in p.items()),(t,n,period,k)
                        cnt+=1
                    q=Counter()
                    for x,j in p.items():
                        for y in (2*x,2*x+n+1):
                            q[y%2**(h+1) if period else y]+=j
                    p=q
                b=advance(a,n+1)
                mn,en=stats(b,n+1)
                assert en==2*(e+m)
                assert b[0]==2*a[0]+(0 if (n+1)%2 else 2*a[(n+1)//2])
                if n:
                    for j in range(7):
                        d=diff(b,n+1,j,n+1)
                        old=diff(a,n,j+1,n+1)
                        assert d==old+2*(n+1)*a[n+1],(n,j,d,old)
                        assert old*n>=diff(a,n,j+1,n)*(n+1)-n*(2**(j+2))*m
                        cnt2+=1
                cnt3+=1
                a=b
    print('direct correlation entries',cnt,'saw identities and inequalities',cnt2,'energy transitions',cnt3)

def floating(end,lib):
    i,d=ct.c_int,ct.c_double
    f=lib.run_energy
    f.argtypes=[i,i,i,ct.c_void_p,ct.c_void_p,i,ct.c_void_p,ct.c_void_p]
    f.restype=None
    print('domain t n A A/n E/n^2 nM/E (M-2E/n)/A rel_error')
    for t,period in [(0,False),(0,True),(end//2,False),(end//2,True)]:
        points=[2**j for j in range(3,end.bit_length()) if t<=2**j<=end]
        if t: points=sorted(set([t,t+1,5*t//4,3*t//2,7*t//4,end]))
        k=len(points)
        arr=(d*(k*6))()
        f(t,end,int(period),(d*(end+2))(),(d*(end+2))(),k,(i*k)(*points),arr)
        for j,n in enumerate(points):
            a,adj,m,e,u,err=arr[6*j:6*j+6]
            assert err<5e-10 and n*m/e<=3.0000001
            print('mod' if period else 'exact',t,n,*('%.10g'%x for x in (a,a/n,e/n**2,n*m/e,u,err)),flush=True)

if __name__=='__main__':
    check()
    with compile_local('energy',('-march=native',)) as lib:
        floating(int(sys.argv[1]) if len(sys.argv)>1 else 16384,lib)
