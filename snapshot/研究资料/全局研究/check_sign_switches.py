"""Full enumeration of sign switches, the two missing patterns, and moving edge counts."""
from collections import Counter
from check_local_power_gap import down
from check_free_positions import W
from itertools import accumulate


def tables(h):
    H=1<<h
    _,M=down(h)
    C=int(M[2])
    P=Counter(W(x)%H for x in range(H))
    J={1<<a:int(M[a-1]+M[a]) for a in range(3,h,2)}
    assert P[2]==4*C and sum(J.values())==h-2-h%2
    return C,P,J


def check(h,l,q):
    H=1<<h
    S=q*(H<<l)
    t=S-h
    C,P,J=tables(h)
    delta=1+h%2
    omega=4*C+h-2-h%2
    side=Counter()
    switches=Counter()
    full=set()
    prefixes=Counter()
    mov=[(Counter(),Counter()) for _ in range(l+1)]
    end_list=Counter()
    dead=0
    for r in range(1,t+1):
        z=r
        X=0
        for i in range(t+1,S+1):
            b,z=divmod(2*z,i)
            X=2*X+b
        if not z:
            dead+=1
            continue
        z0=z
        v=(W(X)-1)%H+1
        assert z%H==v%H
        signs=0
        word=0
        change=0
        prev=0
        for j in range(l+1):
            if j:
                b,z=divmod(2*z,S+j)
                assert b==prev
                word=2*word+b
            assert z>0 and 2*z!=S+j+2
            high=int(2*z>S+j+2)
            signs=2*signs+high
            if j:change=2*change+(high^prev)
            prev=high
            d=min(z,S+j+2-z)
            if d<=(H//2)<<j:mov[j][high][d]+=1
        if q==1:
            assert z0==H*word+v and prev==(v>H//2)
            assert r==(X<<l)+word-(W(X)-1)//H
            assert (X,change) not in full
            full.add((X,change))
            side[signs]+=1
            switches[change]+=1
            prefixes[word]+=1
            end_list[l+1-(change&-change).bit_length() if change else 0]+=1
    assert dead==4*C-1
    if q==1:
        for j in range(1<<l):
            assert switches[j]==H-(omega if j==0 else delta if j==1 else 0)
            assert prefixes[j]==H-(omega+delta if j==(1<<l)-1 else 0)
        for j in range(2<<l):
            assert side[j]==H//2-(omega if j==(2<<l)-1 else delta if j==(2<<l)-2 else 0)
        for j in range(l+1):
            expect=H-omega if not j else (H<<(j-1))-(delta if j==l else 0)
            assert end_list[j]==expect
        for X in range(H):
            v=(W(X)-1)%H+1
            bad=v==H or any(v==H+2-(1<<a) and
                        (H-1-X)%(1<<(a-1))==0 for a in range(2,h+1))
            assert ((X,int(v<=H//2)) not in full)==bad
    cells=0
    for j in range(l+1):
        num=Counter(j*n-W(n) for n in range(1<<j))
        bottom,top=mov[j]
        count=0
        a=b=0
        losses=P[2]
        first,last=Counter(),Counter()
        for v in range(2,H//2+1,2):
            count+=P[v]
            losses+=J.get(v,0)
            for u in num:
                key=(v<<j)-u
                L=P[v]*num[u]-delta*int(q==1 and j==l and v==2 and u==(2<<j)-j-2)
                R=P[v]*num[u]-int(u==0)*(P[2] if v==2 else J.get(v,0))
                assert L>=0 and R>=0
                if L:first[key]=L
                if R:last[key]=R
                a+=L;b+=R
                cells+=2
            assert a==(count<<j)-delta*int(q==1 and j==l)
            assert b==(count<<j)-losses
        assert first==bottom and last==top
    return t,cells


if __name__=="__main__":
    tests=total=cells=0
    for h in range(5,15):
        for l in range(1,17-h):
            for q in (1,2,3):
                n,k=check(h,l,q)
                tests+=1;total+=n;cells+=k
    print("parameter sets",tests,"starts",total,"moving side entries",cells,flush=True)
