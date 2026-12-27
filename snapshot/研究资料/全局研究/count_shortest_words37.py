from collections import defaultdict
from word_stats37 import T,C,S,J,here,dst
Z=2071605984630
H=8222637803616
M=353617531486
V1,V2,V3=608231808384,619986226720,969355365422
A=[M,V1,V2,V3]
B=[Z,H,J]

def rows():
    allrows=defaultdict(dict)
    for line in dst.read_text(encoding='ascii').splitlines():
        if line.count('\t')!=7:continue
        u,s,y,t,v,o,e,p=map(int,line.split())
        assert s<t and not ((y|s|t|v)&1)
        allrows[u][s]=(y,t,v,o,e,p)
    return allrows

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def full(s,t):
    assert (s|t)%2==0
    return ((t-s)//2,(t-s)//2,(t-s)*(t+s+1)//2)

def invert(s,t,total):
    return tuple(x-y for x,y in zip(full(s,t),total))

def trace(data,seed,s,t,sign):
    p=s
    total=(0,0,0)
    last=None
    while p<t:
        y,q,v,o,e,w=data[seed][p]
        assert q<=t and (last is None or y==last)
        assert 0<=o<=(q-p)//2 and 0<=e<=(q-p)//2 and w%2==o%2
        val=o,e,w
        if sign<0:val=invert(p,q,val)
        total=add(total,val)
        sign*=1 if v>0 else -1 if v<0 else 0
        p=q
        last=abs(v)
        assert sign!=0 or p==t
    return sign*last,total

def short(data,shift,target):
    # v at n equals n. First shift bits are all 1.
    seed={2:8,4:32}[shift]
    w,counts=trace(data,seed,T,C,+1)
    assert w>0 if shift==4 else w<0
    v,counts2=trace(data,8,C,target,1 if w>0 else -1)
    assert v==target-2
    return add(add(full(T-shift,T),counts),add(counts2,(0,1,target)))

def between(data,a,b):
    v,counts=trace(data,8,a,b,+1)
    assert v==b-2
    return add(counts,(0,1,b))

def line(n,m,d):
    o,e,p=d
    k=o+e
    assert m%2==0 and p%2==o%2
    assert (n+1)*k<=p<=m*k
    return n,m,k,o,e,m-n-k,p

def verify_cuts(data,final):
    checks=0
    for a,t in zip([M,Z,H],[Z,H,J]):
        if t>final:continue
        for row in (here/f'replay_signs_{a}_{t}.tsv').read_text(encoding='ascii').splitlines():
            s,b,v,x=map(int,row.split())
            assert data[8][s][1:3]==(b,v)
            checks+=1
    print('previous signed cuts',checks)
    # use positive representatives at both end points
    w,x=trace(data,8,T,C,-1)
    z,y=trace(data,32,T,C,-1)
    assert (w+C+2)//2==172047277304 and (z+C+2)//2==40042114504
    assert w==-z

def report(data,final,save):
    import csv
    verify_cuts(data,final)
    records=[]
    for shift,ms in [(2,A),(4,B)]:
        ms=[v for v in ms if v<=final]
        n=T-shift
        for i,t in enumerate(ms):
            counts=short(data,shift,t)
            records.append(line(n,t,counts))
            for j in range(i):
                s=ms[j]
                direct=between(data,s,t)
                first=short(data,shift,s)
                combined=add(add(first,direct),(0,-1,-s))
                assert counts==combined
                records.append(line(s,t,direct))
    print('ordered rows',len(records))
    for row in records:print(*row)
    if save:
        assert final==J and len(records)==16
        with (here/'shortest_words37.tsv').open('w',encoding='ascii',newline='') as f:
            w=csv.writer(f,delimiter='\t',lineterminator='\n')
            w.writerow('n last count odd even omitted index_sum'.split())
            w.writerows(records)
    return records

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--end',type=int,default=J)
    p.add_argument('--save',action='store_true')
    args=p.parse_args()
    report(rows(),args.end,args.save)
