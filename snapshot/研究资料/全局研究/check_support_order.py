"""Independent mask enumeration, inclusion and partition checks."""
from collections import Counter
from functools import lru_cache
from pathlib import Path


def words(t,h):
    out=[]
    for r in range(t+1):
        z=r
        x=0
        for i in range(t+1,t+h+1):
            d,z=divmod(2*z,i)
            x=x*2+d
        out.append((x,z))
    return out


def full_check():
    count=Counter()
    for t in range(2,181):
        M=1<<t.bit_length()
        h=M-t
        early=words(t,h)
        late=words(t,h+M.bit_length()-1)
        zero={x:r for r,(x,z) in enumerate(early) if z==0}
        for b,(B,y) in enumerate(early):
            c=sum(1 for a in zero if a&B==a)
            answers=[]
            for a,(A,x) in enumerate(early):
                yes=(A&B==A and x in (0,y))
                assert yes==(late[a][0]&late[b][0]==late[a][0] and late[a][1]<=late[b][1])
                if yes:
                    assert a<=b
                    assert early[b-a]==(B^A,y-x)
                    assert A in zero or B^A in zero
                    answers.append(a)
                count['pairs']+=1
            assert len(answers)==c*(1+(y>0))
            count['relations']+=len(answers)
            if h<=10:
                bymask=set()
                mask=B
                while True:
                    val=sum((M-k)<<k for k in range(h) if mask>>k&1)
                    if val%(1<<h)==0:
                        assert zero[mask]==val>>h
                        bymask.add(mask)
                    if mask==0:break
                    mask=(mask-1)&B
                assert c==len(bymask)
                count['masks']+=1
    print('ordinary',count,flush=True)


def alternative(h):
    # Generate all admissible sets by strictly decreasing layer numbers.
    good=[]
    for init in range(1,h-1):
        y=init
        x=0
        for j in range(h-1,1,-1):
            d,y=divmod(2*y,j)
            if y==j-1:
                break
            x|=d<<j
            if y==0:
                assert sum(k<<k for k in range(2,h) if x>>k&1)==init<<h
                good.append(x)
                break
    @lru_cache(None)
    def ways(x):
        if x==0:return 0,1,1
        first=x&-x
        height=tot=maxcount=0
        for b in good:
            if b&first and b&x==b:
                k,c,r=ways(x^b)
                tot+=c
                if height<k+1:height,maxcount=k+1,r
                elif height==k+1:maxcount+=r
        return height,tot,maxcount
    k,c,r=ways((1<<h)-4)
    return k+1,c,r


def audit():
    first={};counts=Counter();n=0;total=0;largest=0
    for line in Path('power_partitions.tsv').read_text().splitlines()[1:]:
        i,a,c,d,b=line.split()
        h,a,c,d=map(int,(i,a,c,d))
        items=list(map(int,b.split(',')))
        assert len(items)==a-1 and sum(items)==h-2
        assert all(x>sum(items[j+1:]) for j,x in enumerate(items))
        if h<=700 or h in [1024,2048,4096]:
            assert alternative(h)==(a,c,d)
            n+=1
        first.setdefault(a,h);counts[a]+=1;total+=c;largest=max(largest,c)
    print('independent tables',n,'records',first,'histogram',counts,
          'total',total,'maximum table',largest)


if __name__=='__main__':
    full_check()
    audit()
