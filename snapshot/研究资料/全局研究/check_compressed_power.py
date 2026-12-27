"""Exact lower bounds and direct trajectory checks for compressed power windows."""
from fractions import Fraction as Q
from math import log2,exp,log
from random import Random
from construct_window_controls import weight

def val(y):
    return (y&-y).bit_length()-1
def speed(n):
    return {1:Q(1),3:Q(7,5),5:Q(1),7:Q(5,3)}.get(n%8,Q(0))

def table():
    for n,L,phi in ((3,5,[0,0,1,0]),(7,3,[0,0,1,2])):
        for c in range(0,8,2):
            waits=[]
            for r in range(4):
                u=r
                j=0
                while u and j<=7:
                    u=(((c+(n-1)*j)*u-weight(u))//2+(u&-u))%4
                    j+=1
                assert u==0
                c2=(c+j*(n-1)-2)%8
                assert j<=L+phi[c//2]-phi[c2//2]
                waits.append(j)
            print('n',n,'c',c,'steps for x=0,1,2,3:',*waits)
    for c in range(0,128,2):
        for x in range(1,800):
            assert ((c*x-weight(x))//2+(x&-x))%4 == [0,c//2+1,c+1,3*c//2][x%4]%4

def compute(n,a,y,side=0,verify=True):
    # side=0 means the initial lower distance is z, side=1 means its complement.
    M=1<<n
    start=M+a
    assert 1<=y<=M//2 and (not side or y>=3)
    z=y if not side else start+2-y
    # Require the elementary gap used for excluding A<=x-2.
    G=y
    hprev=0
    done=0
    passed=0
    old=0
    r=speed(n)
    prod=1
    record=None
    for i in range(n):
        assert 5+val(G)>=i*r
        s=start+i*n-hprev
        v=val(G)
        w=G>>hprev
        k=n-(v-hprev)
        c=a+(i+1)*n-v
        x=G>>v
        assert w<=M//2 and 1<=k<=n and x<1<<k
        gap=c-x.bit_length()+1
        if gap<10:break
        nextG=(a+(i+1)*n)*G-weight(G)+(2<<v)
        target=nextG>>v
        assert target==c*x-weight(x)+2
        if target>M//2:break
        prod*=a+(i+1)*n
        if prod*y<=M//2:old=i+1
        if prod.bit_length()+y.bit_length()+12<=n+int(i*r):passed=i+1
        if verify:
            assert s+ k==start+(i+1)*n-v
            assert (s+2-z if side else z)==w
            word=0
            for j in range(1,k+1):
                b,z=divmod(2*z,s+j)
                word=(word<<1)+(b^side)
                d=min(z,s+j+2-z)
                assert d>=min(w<<j,gap//2)
                if s+j-start>=2:assert d>2
            assert word==x-1
            assert (z if side else s+k+2-z)==target
        done=i+1
        B=log2(prod)
        ratio=nextG/(prod*y)
        record=(done,done*n-v,old,passed,v,val(nextG),ratio,exp(-(B-done/log(2))/n))
        side^=1
        G=nextG
        hprev=v
    return record

if __name__=='__main__':
    table()
    rng=Random(177358)
    steps=trials=0
    for n in [32,33,35,39,53,62,64,71,97,99,101,103,127,128,255,256,513,515,517,519]:
        for a in [0,1,n//2,n,2*n,3*n]:
            for side in range(2):
                for y in ([1,2] if side==0 else [3,4])+[rng.randint(1+2*side,1<<(n//2)),1<<(n//3)]:
                    r=compute(n,a,y,side)
                    if r:
                        trials+=1
                        steps+=r[1]
    print("actual histories",trials,"actual steps",steps,flush=True)
    print("unit at M+1: n, confirmed segments, actual step horizon, unshifted product mark, sufficient mark, v_previous, v_current, factor ratio, estimate")
    for n in [255,256,257,259,261,263,1024,1025,1027,1029,1031,4097,4099,4101,4103]:
        r=compute(n,1,1,0,n<1500)
        print(n,*r,flush=True)
