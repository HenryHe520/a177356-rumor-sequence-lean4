"""Full enumeration at moderate n, repeatable samples at large n."""
import ctypes as ct
from math import exp
from route import compile_local,U
def trial(lib,n,a,B=4,limit=0,check=False):
    M=2**n
    S=M+a
    size=limit or S
    assert 0<S<2**62 and 0<B<10 and n<=60
    bins=(U*(B*16))()
    cross=(U*(1<<B))()
    lib.experiment(n,a,B,size,int(bool(limit)),177356241224+abs(a),bins,cross)
    assert sum(cross)==size
    if check:
        assert not limit
        c=[0]*(16*B)
        cc=[0]*(1<<B)
        for z in range(1,S+1):
            m=S
            d=min(z,m+2-z)
            lo=hi=visits=mask=0
            for k in range(B):
                old=lo+hi
                for j in range(n):
                    m+=1
                    b,t=divmod(2*z-1,m)
                    z=t+1
                    v=m+2-z
                    if b:lo+=z<=M//n
                    else:hi+=v<=M//n
                    visits+=min(z,v)<=M//n
                    d=min(d,z,v)
                h=lo+hi
                mask|=int(h>old)<<k
                row=[int(d>v) for v in [M//(4*n),M//(2*n),M//n,2*M//n]]
                row+=[h,lo,hi,visits,h*(h-1),lo*hi]+[int(min(h,5)==i) for i in range(6)]
                for i,val in enumerate(row):c[k*16+i]+=val
            cc[mask]+=1
        assert c==list(bins) and cc==list(cross)
    print('n',n,'offset',a,'samples' if limit else 'all',size,'independent check',check)
    print('B  prob_no_hit_for_y=0.25,0.5,1,2  E_heads E_low E_high E_visits E_heads*(heads-1) E_low*high  P_heads=0,1,2,3,4,5+')
    for k in range(B):
        row=list(bins[16*k:16*k+16])
        assert row[4]==row[5]+row[6] and sum(row[10:])==size
        print(k+1,' '.join(f'{x/size:.6f}' for x in row))
    print('P(no new hit within row) by row',' '.join('%.6f'%(sum(cross[x] for x in range(1<<B) if not (x>>k&1))/size) for k in range(B)),flush=True)
if __name__=='__main__':
    with compile_local('boundary_counts') as lib:
        lib.experiment.argtypes=[ct.c_uint,ct.c_int64,ct.c_uint,U,ct.c_int,U,ct.POINTER(U),ct.POINTER(U)]
        lib.experiment.restype=None
        for a in (-221,0,1011):trial(lib,11,a,check=True)
        for n,a in [(16,0),(19,-2**10),(20,0),(21,21234)]:trial(lib,n,a)
        for n,a in [(32,-1000),(45,0),(59,3300),(60,0)]:trial(lib,n,a,limit=600000)
    for k in range(1,5):
        print('limits',k,' '.join('%.6f'%exp(-k*y) for y in (.25,.5,1,2)),k,k/2,k/2,2*k,k*k,k*k/4)
