"""All offsets: descending interior states versus ordinary positive endpoints."""
from collections import Counter
from route import here


def arrivals(h,q):
    S=q<<h
    t=S-h
    low=[Counter() for _ in range(h)]
    upper=[Counter() for _ in range(h)]
    for r in range(1,t+1):
        z=r
        for i in range(h-1,-1,-1):
            m=S-i
            z=2*z%m
            if z<=max(2,i):low[i][z]+=1
            if m+2-z<=i:upper[i][m+2-z]+=1
            if not z:break
    return low,upper


def down(h):
    states={j:[0] for j in range(1,h-2)}
    marks=Counter()
    high={}
    upper_witness={}
    for i in range(h-1,2,-1):
        follow={}
        for z,words in states.items():
            b,v=divmod(z*2,i)
            if v in (i-1,0):
                marks[i]+=len(words)
            elif v!=i-2:
                follow.setdefault(v,[]).extend(2*y+b for y in words)
        states=follow
        p=1<<(h-i)
        got=Counter([2*p] if 2*p<i else [])
        for R,words in states.items():
            for y in words:
                j=((y+1)&-(y+1)).bit_length()-1
                z=i-R+(2<<j)-2
                if z<i:
                    assert z>=3
                    got[z]+=1
        high[i]=got
        upper_witness[i]=sum(map(len,states.values()))
    marks[2]=1+sum(c for i,c in marks.items() if i%2==0)
    marks[0]=marks[1]=2*marks[2]
    return marks,high,upper_witness

def test(h,q):
    low,upper=arrivals(h,q)
    marks,high,nstates=down(h)
    for i in range(h):
        assert marks[i]==low[i][i%2]
        assert low[i][1-i%2]==0
        if i<3:continue
        assert upper[i][i] and low[i][i]
        del upper[i][i]
        assert high[i]==upper[i]
        assert bool(high[i])==bool(nstates[i])
        assert sum(high[i].values())>=nstates[i]//2
        shifted=high[i].copy()
        p=1<<(h-i)
        if p<i:shifted[p]+=1
        for k in range(i,h):
            r=(1 if k%2 else 2)<<(k-i)
            if r<i:shifted[r]+=marks[k]
        assert shifted==Counter({z:c for z,c in low[i].items() if 0<z<i}),(h,q,i,shifted,low[i])
    return len(marks),sum(not m for m in nstates.values())

if __name__=="__main__":
    n=0;offsets=0
    for h in range(5,17):
        for q in ([1,2,3,4,5] if h<=11 else [1,2]):
            f,g=test(h,q)
            n+=(q<<h)-h;offsets+=h-3
        print(h,f,g,flush=True)
    print("checked",n,"starts",offsets,"windows")
    for k in [27,28]:
        h=1<<k
        rows=(here/f"down_offsets_{h}.tsv").read_text().splitlines()[1:]
        rows=[tuple(map(int,line.split())) for line in rows]
        a=rows[3][0];i=a
        while (2<<(a-i))<i:i-=1
        assert (2<<(a-i))>=i and (1<<(a-i))<i+1
        print(k,"rows",len(rows),"first at",rows[3],"next",rows[4],
              "last i with both distances >=i",i,"exceptions",a-i,flush=True)
