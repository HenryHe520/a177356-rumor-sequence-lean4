"""Exact forward check of separated free quotient digits, including high-end losses."""
from collections import defaultdict
from random import Random


def schedule(L,k):
    a=[L]
    while len(a)<k:a.append(a[-1]+(1<<a[-1]))
    return a


def W(x):
    ans=0
    while x:
        l=x&-x
        ans+=l*(l.bit_length()-1)
        x-=l
    return ans


def blocks(v,h):
    return [j for j in range(1,h+1) if not ((v-h+j)&((1<<j)-1))]


def forward(v,h):
    t=v-h
    out=defaultdict(dict)
    for r in range(1,t+1):
        x=0
        z=r
        for m in range(t+1,v+1):
            b,z=divmod(2*z,m)
            x=2*x+b
            if z==0:break
        if m==v:
            assert x not in out[z]
            out[z][x]=r
    return out


def bigone(d):
    return d>0 and (d&(d-1))==0


def allowed(v,h,z,x):
    if not z:return bool(x&1)
    d=v+2-z
    return not (bigone(d) and d<=(1<<h) and (x+1)%(d//2)==0)


def verify(v,h):
    t=v-h
    S=blocks(v,h)
    mask=sum(1<<(h-j) for j in S)
    table=forward(v,h)
    all_words=defaultdict(list)
    for x in range(1<<h):
        all_words[W(x)% (1<<h)].append(x)
    stats=[0]*6
    for z in range(v):
        group=all_words[z%(1<<h)]
        real=table.get(z,{})
        assert bool(real)==bool(group)
        if not group:continue
        stats[0]+=1
        expect={x:(z+v*x-W(x))>>h for x in group if allowed(v,h,z,x)}
        assert expect==real
        stats[1]+=len(real)
        stats[2]+=len(group)-len(real)
        if z and len(real)<len(group):stats[3]+=1
        for base in group:
            if base&mask:continue
            stats[4]+=1
            d=0
            kept=0
            while True:
                x=base|d
                if x in real:
                    delta=sum((t+j)>>j for j in S if x>>(h-j)&1)
                    assert real[x]==((z+v*base-W(base))>>h)+delta
                    kept+=1
                else:
                    assert x&1 if z else not x&1
                if d==mask:break
                d=(d-mask)&mask
            assert 1<<(len(S)-1)<=kept<=1<<len(S)
            stats[5]+=kept==1<<len(S)
    assert len(table[2])==2*len(table[0])-int(v==1<<h)*(1+h%2)
    assert [z for z in table if z and v+2-z not in table]==[2]
    assert stats[3]<=h-1
    if h>=5:
        ch=0
        for r in range(1,h-1):
            for m in range(h-1,1,-1):
                r=2*r%m
                if r==0:break
            ch+=int(m==2)
        assert len(table[0])==2*ch
        assert stats[2]-len(table[0])==h-1
        assert v-h-stats[1]==2*ch-1
    assert stats[2]==v-stats[1]
    assert v-h-stats[1]==stats[2]-h
    return stats

def check_long(L,k):
    rng=Random(L+10*k)
    times=schedule(L,k)
    H=times[-1]
    v=5<<H
    sums=[0,0,0]
    for offset in range(L):
        h=H-offset
        S=[j-offset for j in times]
        assert set(S)<=set(blocks(v,h))
        mask=sum(1<<(h-j) for j in S)
        for j in range(32):
            x=rng.getrandbits(h)&~mask
            if j<3:x=0
            if j==3:x=((1<<h)-1)^mask
            z=W(x)%(1<<h)
            if j==1:z=1<<h
            if j==2:z=v-(1<<h)
            if j==3:z=v+2-(2<<h)
            if j>3:z+=rng.randrange(5)<<h
            start=(z+v*x-W(x))>>h
            for code in range(1<<k):
                y=x|sum(1<<(h-m) for a,m in enumerate(S) if code>>a&1)
                if not allowed(v,h,z,y):
                    sums[2]+=1
                    continue
                r=start+sum((v-h+m)>>m for a,m in enumerate(S) if code>>a&1)
                assert 0<r<=v-h
                for m in range(v-h+1,v+1):
                    b,r=divmod(2*r,m)
                    assert b==((y>>(v-m))&1)
                    assert r>0 or m==v
                assert r==z
                sums[int(not z)]+=1
    print("large",L,k,times,"positive,firstzero,rejected",sums,flush=True)


if __name__=="__main__":
    totals=[0]*6
    nr=0
    for h in range(1,13):
        for q in range(1 if h>=2 else 2,9):
            v=q<<h
            s=verify(v,h)
            totals=[x+y for x,y in zip(totals,s)]
            nr+=v-h
        print("h",h,"free",blocks(4<<h,h),"q=8",s,flush=True)
    print("all",nr,"terminals,roots,rejected,highloss,cubes,full",totals)
    for L,k in [(6,2),(2,3),(1,4)]:check_long(L,k)
    print("OK")
