"""Prescribe the very end of a two-copy expansion and check both greedy words."""
from itertools import product
from math import comb
from collections import defaultdict
from pathlib import Path
import numpy as np
import argparse

def tail(word):
    h=len(word)
    assert h>0 and word[-1]==1 and set(word)<={0,1,2}
    a=sum(d<<j for j,d in enumerate(reversed(word)))
    b=sum(j*(d<<j) for j,d in enumerate(reversed(word)))
    m=(b*pow(a,-1,1<<h))%(1<<h)
    assert not m%2
    return a,b,m

def carry(m,word):
    a,b,r=tail(word)
    h=len(word)
    assert m%(1<<h)==r
    y=(m*a-b)>>h
    z=y
    for i,d in enumerate(word,m-h+1):
        assert 0<z<=2*i+1
        z=2*z-i*d
    assert z==0
    return y

def audit():
    count=hits=0
    for h in range(1,6):
        for head in product(range(3),repeat=h-1):
            word=head+(1,)
            a,b,r=tail(word)
            for k in range(1,7):
                q=1<<k
                S=1<<h
                t=np.arange(q,dtype=np.int64)
                m=(1<<(h+k+1))+r+S*t
                n=m-h
                z=(m*a-b)//S-n-2
                assert np.all((m*a-b)%S==0)
                for idx in (0,q-1):assert carry(int(m[idx]),word)==int(z[idx]+n[idx]+2)
                x=np.arange(q)
                W=sum(j*(x&(1<<j)) for j in range(k))
                T=np.zeros(q,dtype=np.int64)
                for j in range(q):
                    v=n[j]*x-W
                    P=np.bincount(v%q,minlength=q)
                    T[j]=P@P[(x-z[j])%q]
                assert T.sum()==q*q
                count+=1
                hits+=int(T.sum())
                # Direct identities with an independently chosen pair of k-bit words.
                for s in range(3):
                    i=(13*k+h+s)%q
                    u=(13*s+h+2)%q
                    v=(r+7*s+1)%q
                    f=n[i]*(u-v)-W[u]+W[v]
                    g=m[i]*(a-S+1)-b+((h-2)*S+2) # F_m(word-1)
                    assert g-m[i]-2+S*f==S*(z[i]+f)
    print("complete-period kernels",count,"solutions",hits,flush=True)

def back(u,n,target,gap):
    val=np.full(2*n+4,-1,dtype=np.int16)
    val[target]=gap
    choices=[]
    for i in range(n,u,-1):
        best=np.full(2*i+2,-1,dtype=np.int16)
        move=np.full(2*i+2,-1,dtype=np.int8)
        for a in range(3):
            lo=1+i*a//2
            hi=min(2*i+1,(len(val)-1+i*a)//2)
            nxt=val[2*lo-i*a:2*hi-i*a+1:2]
            v=np.where(nxt>=0,np.minimum(gap,nxt+1),-1) if a!=2 else np.where(nxt>=gap-1,0,-1)
            sl=slice(lo,hi+1)
            move[sl][v>best[sl]]=a
            best[sl]=np.maximum(best[sl],v)
        val=best
        choices.append(move)
    return choices[::-1],int(np.sum(val[1:u+2]<0))

def verify(u,n,word,gap,rows):
    m=n+len(word)
    r=np.arange(1,u+2,dtype=np.int64)
    y=r.copy()
    turn=np.zeros_like(r)
    last=np.full_like(r,-gap)
    parts=[[],[]]
    total=np.zeros_like(y)
    for i in range(u+1,m+1):
        if i<=n:a=rows[i-u-1][y].astype(np.int64)
        else:a=np.full_like(r,word[i-n-1])
        assert np.all(a>=0)
        y=2*y-i*a
        if i==n:assert np.all(y==carry(m,word))
        if i<m:assert np.all((y>=1)&(y<=2*i+3))
        else:assert np.all(y==0)
        if i<=n:
            assert np.all((a!=2)|(i-last>=gap))
            last[a==2]=i
        for side in range(2):
            parts[side].append(((a==2)|((a==1)&((turn&1)==side))).astype(np.int64))
        turn+=a==1
        total+=a==2
    ends=[]
    for bits in parts:
        rest=np.zeros_like(r)
        end=np.zeros_like(r)
        for i,bit in zip(range(m,u,-1),bits[::-1]):
            assert np.all((bit==1)|(rest<i))
            rest=(rest+i*bit)//2
            end=np.maximum(end,i*bit)
        assert np.all((end>u)&(rest<u))
        ends.append(end)
    assert np.all(np.maximum(*ends)==m)
    if not 2 in word:
        assert np.all(ends[0]!=ends[1])
        if sum(word)>=2:
            p=m-1-word[-2::-1].index(1)
            assert np.all(np.minimum(*ends)==p)
    return int(max(total))

def search(words,H,gap=4):
    missed=done=roots=0
    summary=[]
    stop=Path(__file__).with_name('pause_replay.flag')
    for word in words:
        if stop.exists():raise InterruptedError()
        X,W,r=tail(word)
        h=len(word)
        label=''.join(map(str,word))
        for m in range((1<<H)+r,(2<<H),1<<h):
            n=m-h
            u=n-112
            rows,fail=back(u,n,carry(m,word),gap)
            if fail:continue
            mx=verify(u,n,word,gap,rows)
            roots+=u+1
            summary.append((label,r,m,u,carry(m,word),mx))
            done+=1
            break
        else:
            print("not found",label,"in this finite search",flush=True)
            missed+=1
    print("h, H, gap in main part, words, failures, roots",h,H,gap,done,missed,roots,flush=True)
    return summary

def go():
    audit()
    cases=search([w+(1,) for w in product((0,1),repeat=6)],11)
    cases+=search([w+(1,) for w in product((0,1,2),repeat=4)],11)
    for label,r,m,u,y,mx in cases:
        if label in ['0000001','1000001','1111111','22221','02001']:
            print(label,r,m,u,y,mx)
    with Path(__file__).with_name("prescribed_endings.tsv").open("w",encoding="ascii",newline="\n") as out:
        print("word","residue","m","u","splice","max_duplicates",sep="\t",file=out)
        for row in cases:print(*row,sep="\t",file=out)
if __name__=="__main__":go()
