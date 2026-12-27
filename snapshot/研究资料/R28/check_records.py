"""Check the record-layer formula independently by prefix dynamic programming."""
from collections import Counter

def compare(t,x,horizon):
    z=x
    table={x:0}
    cuts=[]
    pending=None
    updates=0
    for m in range(t+1,t+horizon+1):
        old=table.get(0,-1)
        nxt={}
        for y,word in table.items():
            for b in (0,1):
                v=2*y-m*b
                if 0<=v<=m+1:
                    nxt[v]=max(nxt.get(v,-1),2*word+b)
        table=nxt
        observed=0 in table and table[0]>2*old
        z=2*z%m
        updates+=1
        predicted=z==0 or (z==2 and pending is not None and m>pending+1)
        assert observed==predicted,(t,x,m,z,pending,observed)
        if z==0:break
        if predicted:
            cuts.append((pending,m))
            pending=None
        if z==1:pending=m
    return cuts,updates

if __name__=='__main__':
    bins=Counter()
    total=0
    for t in range(1,161):
        for x in range(1,t+1):
            cuts,n=compare(t,x,512)
            bins[len(cuts)]+=1
            total+=n
    print('Seeds:',sum(bins.values()),'steps through first zero or horizon:',total)
    print('Number of records before death or horizon -> seed count:',dict(bins))
    for t,x in [(207,1),(75,1),(32,2),(31,1),(4926,2464)]:
        cuts,n=compare(t,x,12230-t)
        if t==4926: assert cuts[:2]==[(4927,5448),(5531,6936)]
        print((t,x),'unit and record layers:',cuts,'last checked layer:',t+n)
    print('PASS record formula')
