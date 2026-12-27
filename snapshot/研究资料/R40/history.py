"""All 24-step history counts on the progression q=122 mod 2^24."""
import numpy as np
from check import M0, HERE, back, box

def profile(h):
    # After i..h-1 the partial weights are multiples of 2^i.
    v = np.array([1],dtype=np.int32)
    for i in reversed(range(h)):
        a = np.zeros(2*len(v),dtype=v.dtype)
        a[::2] = v
        v = a + np.roll(a,(11+i-M0)%len(a))
        assert v.sum()==len(v) and v.min()>=0
    first = v.copy()
    for shift in box(122,0)[1:]:
        first += np.roll(v,-shift)
    second = np.roll(first,-122)
    print('h, max per corner, max per group',h,int(v.max()),int(first.max()))
    del v
    total = np.bincount(first+second)
    print('counts of total histories', [(i,int(a)) for i,a in enumerate(total) if a])
    print('neither, left only, right only, both',*[np.count_nonzero((((first>0)==l)&((second>0)==r))) for l,r in [(0,0),(1,0),(0,1),(1,1)]])
    for x in (1,6,7,21,122,2786,4922,10277,86450):
        if h==24:
            print('x',x,'formal',first[x],second[x],'actual at k=0',*[len(back(M0-11,box(122,z),h)) for z in (x,x+122)])
    rich_only = poor_only = 0
    for i in range(4):
        left,right=first[i::4],second[i::4]
        if i>1:
            left,right=right,left
        rich_only += np.count_nonzero((left>0)&(right==0))
        poor_only += np.count_nonzero((left==0)&(right>0))
    print('six-lift group alone, two-lift group alone',rich_only,poor_only)
    width = int(first.max())+1
    pair = np.bincount(first*width+second)
    with (HERE/'history24.tsv').open('w',encoding='utf8') as f:
        print('left','right','number_of_residues',sep='\t',file=f)
        for i,n in enumerate(pair):
            if n:
                print(*divmod(i,width),n,sep='\t',file=f)
    assert int(np.dot(total,np.arange(len(total))))==8*(1<<h)

if __name__=='__main__':
    profile(24)
