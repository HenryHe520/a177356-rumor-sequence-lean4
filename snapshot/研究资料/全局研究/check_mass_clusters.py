"""Finite audits of the identities, enumeration and main-term families."""
from check_mass_two import mass
from random import Random
from collections import Counter

def audit(a,b):
    # r[j] is its integer numerator on denominator 2**j.
    h=max(abs(a).bit_length()+abs(b).bit_length()+16,-a//b+3 if b else 0)
    r=[(a+j*b)%(1<<j) for j in range(h+3)]
    e=[(r[i+2]-2*r[i+1]+r[i])>>i for i in range(h)]
    assert e[-1]==0
    assert a==-sum((i+1)*(x<<i) for i,x in enumerate(e))
    assert b==r[1]+sum(x<<i for i,x in enumerate(e))
    A=a+2*b-sum((a+j*b)>>j for j in range(1,h+1))
    assert A==2*r[1]+sum(e)
    assert A>0 and sum(map(abs,e))<=9*A
    return A

def isunit(a,b):
    while (a|b)%2==0:
        a,b=(a+b)//2,b//2
    return (a,b) in [(1,0),(-1,1),(-2,1),(-3,1),(-9,3)]

def families():
    rng=Random(2623)
    for r in range(1,8):
        good=0
        # The generic ranges here have inter-bit gaps >= 40.
        for rep in range(1000):
            js=[80*i+rng.randrange(40) for i in range(1,r+1)]
            H=80*(r+1)+rng.randrange(40)
            U=sum(1<<j for j in js)
            for c in (1,2,3):
                t=(1<<H)+U-c
                assert 1<<H<=t<2<<H and mass(t,1)==r+2
            a=(4<<H)+U
            if a%3==0:
                good+=1
                t=a//3-3
                assert 1<<H<=t<2<<H and mass(t,3)==r+2
                assert t*6>7<<H
        print("r",r,"k=3",good,"/ 1000   limit",(1-(-.5)**r)/3)

def audit_box(H,K):
    # K is a cutoff for experiments only, never assumed in the proof.
    all_k=Counter()
    first=Counter()
    for t in range(1<<H,2<<H):
        m=min(mass(t,1),mass(t,3))
        first[m]+=1
        q=min([m]+[mass(t,k) for k in range(5,K,2)])
        all_k[q]+=1
    for C in (2,3,4):
        print("H C",H,C,"k=1,3",sum(first[j] for j in range(C+1)),
              "odd k <",K,sum(all_k[j] for j in range(C+1)))

if __name__=="__main__":
    for a in range(-512,513):
        for b in range(int(a<=0),65):
            assert (audit(a,b)==1)==isunit(a,b)
    print("affine identities and primitive units verified in box")
    families()
    for H in (8,10,12,14):
        audit_box(H,256)
