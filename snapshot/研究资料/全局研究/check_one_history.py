"""Read the exact and continuing prefix counts from one folded walk."""
from pathlib import Path
from collections import defaultdict
from argparse import ArgumentParser
import csv

root=Path(__file__).resolve().parent
S=311022909472
J=9242825947646

def read(name):
    points=[tuple(map(int,s.split())) for s in (root/name).read_text(encoding='ascii').splitlines()]
    assert all(x[0]<y[0]<=x[0]+(1<<32) for x,y in zip(points,points[1:]))
    return points

def extract(cuts,limit):
    centers=[m for m,w in cuts if w==0 and m<=limit]
    assert centers[0]==0
    res={}
    for m,w in cuts:
        if m<2 or m>limit or w!=m-2:continue
        if m>2 and m-2 in centers:continue
        count=sum(c<m-1 for c in centers)
        assert count>=1
        res[m]=1<<(count-1)
    ones={m+1:1<<i for i,m in enumerate(centers) if m<limit}
    return centers,res,ones

def check():
    vals={1:1}
    centers=0
    y=0
    cuts=[(0,y)]
    found={}
    one={}
    for m in range(1,20001):
        y=abs(2*y-m)
        cuts.append((m,y))
        nxt=defaultdict(int)
        for x,n in vals.items():
            for d in [0,1]:
                z=2*x-m*d
                if z==0:found[m]=found.get(m,0)+n
                if z==1:one[m]=one.get(m,0)+n
                if 1<=z<=m+1:nxt[z]+=n
        vals=nxt
        centers+=cuts[-2][1]==0
        assert sum(vals.values())==1<<centers
        assert all(abs(2*x-m-2)==y for x in vals)
    cs,rs,os=extract(cuts,m)
    assert rs==found and os==one
    print('exact prefix dynamic comparisons',m,'centers',len(cs),'terminals',len(rs))

def report(limit):
    a=[(0,0)]+read('one_to_sync.tsv')
    b=read('absolute_center37.tsv')
    if limit>S:
        assert a[-1]==(S,S+2-2*82969793960) and a[-1] in b
        a+=[x for x in b if x[0]>S]
    assert limit<=a[-1][0]
    centers,terms,ones=extract(a,limit)
    print('limit',limit)
    print('centers',len(centers),centers)
    print('terminal layers',len(terms),list(terms))
    print('total finite representations',sum(terms.values()))
    print('interior prefixes',1<<sum(c<limit for c in centers))
    print('prefixes extendible with infinite support',sum(terms.values())+(1<<sum(c<limit for c in centers)))
    print('all prefixes',2*sum(terms.values())+(1<<sum(c<limit for c in centers)))
    print('last terminal',max(terms),'count',terms[max(terms)])
    if limit>=J:
        assert [i for i in terms if i>=S]==[353617531486,608231808384,619986226720,
                    969355365422,2071605984630,8222637803616,J]
        assert len({terms[i] for i in terms if i>=S})==1
    with (root/f'one_history_{limit}.tsv').open('w',encoding='ascii',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['m','center','odd_partial_1','finite_last_1','cumulative_finite','all_interior'])
        cum=0
        for m in sorted(set(centers)|set(terms)|set(ones)):
            cum+=terms.get(m,0)
            w.writerow([m,int(m in centers),ones.get(m,0),terms.get(m,0),cum,
                        1<<sum(c<m for c in centers)])
if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--limit',type=int,default=10**13)
    args=p.parse_args()
    check()
    report(args.limit)
