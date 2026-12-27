"""Enumerate the characteristic polynomials of the finite expansions of 1."""
from count_shortest_words37 import rows,trace,add,invert,full,here,S,J,A,B
from collections import Counter
import csv
K=10_000_000_000_000
def k(x):return x[0]+x[1]
def ordered(x):return k(x),*x
def through(data,s,t):
    if t<=S:return trace(data,1,s,t,1)
    assert s<S<t
    x,w=trace(data,1,s,S,1)
    assert abs(x)==145083321554
    y,z=trace(data,8,S,t,1 if x>0 else -1)
    return y,add(w,z)

def calc():
    data=rows()
    c=0
    words=[(0,0,0)]
    groups={}
    factors=[]
    table=[]
    with (here/'one_history_10000000000000.tsv').open(encoding='ascii') as src:
        for row in csv.DictReader(src,delimiter='\t'):
            t=int(row['m'])
            if t==0 or t%2:continue
            v=int(row['finite_last_1'])
            if not v and not int(row['center']):continue
            y,x=through(data,c,t)
            if v:
                if t==2:
                    assert c==0 and x==(1,0,1)
                    z=(1,1,3)
                else:
                    assert abs(y)==t-2
                    z=add(x if y>0 else invert(c,t,x),(0,1,t))
                factors.append(('end',c,t,*ordered(z)))
                vals=[add(w,z) for w in words]
                assert len(vals)==v and all(p%2==o%2 for o,e,p in vals)
                cs=Counter(map(k,vals))
                sizes={p for o,e,p in vals}
                assert len({q%2 for q in cs})==1
                if t>2:
                    assert sum(p%2 for o,e,p in vals)==len(vals)//2
                groups[t]=vals
                table.append((t,c,len(vals),min(cs),max(cs),len(cs),max(cs.values()),min(sizes),max(sizes),len(sizes),len(set(vals))))
            if int(row['center']):
                assert y==0
                factors.append(('join',c,t,*ordered(x)))
                words=[add(w,z) for w in words for z in [x,invert(c,t,x)]]
                c=t
    assert c==212089391806 and len(words)==65536
    assert sum(map(len,groups.values()))==528659 and len(groups)==35
    d=[]
    for t,vals in groups.items():
        if t<1000:
            assert small(t)==Counter(vals)
        d.extend(vals)
    last=through(data,c,J)[1]
    wmin=min(map(k,words))+min(k(last),J-c-k(last))
    pmin=min(w[2] for w in words)+min(last[2],full(c,J)[2]-last[2])
    # 44 consecutive zeros in interior before K would overflow the upper bound.
    assert (1<<44)>K+2
    extra=(K-J)//44
    kcap=wmin+extra
    pcap=pmin+(J+1)*extra
    print('factor counts',Counter(r[0] for r in factors),'centers include 0')
    print('all',len(d),'support range',min(map(k,d)),max(map(k,d)),'distinct',len(set(map(k,d))))
    print('distinct index sums',len(set(p for o,e,p in d)),'joint',len(set(d)))
    print('interior at J minima',wmin,pmin)
    print('further lower bounds',extra,kcap,pcap)
    assert max(map(k,d))<kcap and max(x[2] for x in d)<pcap
    for j in range(1,len(table)):
        if table[j-1][4]>=table[j][3]:print('overlap support',table[j-1][0],table[j][0])
        if table[j-1][8]>=table[j][7]:print('overlap sum',table[j-1][0],table[j][0])
    for t in A+B:print(*next(x for x in table if x[0]==t))
    for fname,header,rr in [('one_factors37.tsv','kind s t k odd even index_sum',factors),('one_stats37.tsv','m c n min_k max_k support_values max_multiplicity min_sum max_sum sum_values joint_values',table)]:
        with (here/fname).open('w',encoding='ascii',newline='') as src:
            w=csv.writer(src,delimiter='\t',lineterminator='\n')
            w.writerow(header.split())
            w.writerows(rr)
def small(t):
    pos=[(1,(0,0,0))]
    for s in range(1,t+1):
        nxt=[]
        for z,x in pos:
            for b in [0,1]:
                w=z*2-s*b
                if (s<t and 1<=w<=s+1) or (s==t and w==0 and b):
                    nxt.append((w,add(x,(b*(s%2),b*(1-s%2),s*b))))
        pos=nxt
    return Counter(x for w,x in pos)
if __name__=='__main__':
    calc()
