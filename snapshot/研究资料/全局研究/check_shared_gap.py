"""Exact simultaneous endpoint exclusions. No random sampling."""
import ctypes as ct
from math import log, floor
import sys
from check_window_law import U, V, B, compile_local


def weight(x):
    return sum((1<<i)*i for i in range(x.bit_length()) if (x>>i)&1)


def replay(h, masks, last, ks, widths, out):
    n=1<<h
    expected=[[0]*(3+len(widths)) for k in ks]
    trajectories=0
    for t in range(n,2*n):
        earlier=0
        for i in range(2,h):
            if masks[i][(t+i)%(1<<i)]:
                earlier=i
        gap=0
        while not masks[h][(t+h+gap)%n]:
            gap+=1
        assert last[t-n]==(h if not gap else earlier)
        for u,k in enumerate(ks):
            if earlier<k<=h:
                v=expected[u]
                v[0]+=1
                v[1]=max(v[1],gap)
                for l,w in enumerate(widths):
                    v[3+l]+=gap>=w
        # Actual paths at all depths <=h, and through the entire certified gap.
        counts=[0]*(h+1)
        for y in range(1,t+1):
            z=y
            trajectories+=1
            for i in range(1,h+max(1,gap)):
                z=2*z%(t+i)
                if z<=1 and 2<=i<=h:
                    counts[i]+=1
                if earlier<i<h+gap and i>=2:
                    assert z>1,(t,y,i,z)
                    if i>max(earlier+1,2):
                        assert z>2,(t,y,i,z)
                if not z:
                    break
        for i in range(2,h+1):
            assert counts[i]==masks[i][(t+i)%(1<<i)],(h,t,i,counts[i])
        # Folding handles every interior expansion without enumerating branches.
        for x in range(1,(t+2)//2+1):
            d=x
            for i in range(1,h+gap):
                d=min(2*d,t+i+2-2*d)
                if i>max(earlier+1,2):
                    assert d>=3,(t,x,i,d)
    for u,k in enumerate(ks):
        v=list(out[u*(3+len(widths)):(u+1)*(3+len(widths))])
        e=expected[u]
        assert v[:2]+v[3:]==e[:2]+e[3:]
        if v[1]:
            t=v[2]
            assert all(not masks[min(i,h)][(t+i)%(1<<min(i,h))]
                       for i in range(k,h+v[1]))
    return trajectories


def main(top):
    assert 3<=top<=29
    last=(B*(1<<top))()
    masks={}
    total=pairs=0
    with compile_local('check_shared_gap') as lib:
        lib.count_endpoints.argtypes=[U,ct.POINTER(V)]
        lib.advance_shared.argtypes=[U,ct.POINTER(V),ct.POINTER(B),ct.POINTER(U),
                                      U,ct.POINTER(U),U,ct.POINTER(U)]
        print("h K eligible max_gap witness counts_for_C=0.25,0.5,1")
        for h in range(2,top+1):
            n=1<<h
            bins=(V*n)()
            assert lib.count_endpoints(h,bins)==0
            ks=sorted({v for v in (2,4,8,12,h) if v<=h})
            widths=[1+floor(c*h*log(h)) for c in (.25,.5,1.)]
            out=(U*((3+len(widths))*len(ks)))()
            assert lib.advance_shared(h,bins,last,(U*len(ks))(*ks),len(ks),
                      (U*len(widths))(*widths),len(widths),out)==0
            if h<=10:
                masks[h]=list(bins)
                for x in range(1,n,2):
                    assert (weight(x)+weight(n-x)-2)%n==0
                    pairs+=1
                total+=replay(h,masks,last,ks,widths,out)
            if h<=10 or h%2==0 or h==top:
                for u,k in enumerate(ks):
                    print(h,k,*out[6*u:6*u+6],flush=True)
            del bins
    print("actual starting pairs checked",total,"odd word pairs",pairs)
    print("gap r means the certified range is K <= i < h+r")
    print("no hit 0/1 for survivors, no hit 2 from K+1")


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 24)
