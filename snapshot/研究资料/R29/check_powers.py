"""Independent tests of the additional hand-proved multiplicity laws."""
from check_coeff import columns
from collections import Counter

def test(t,x,h,bins):
    raw=columns(t,x,h)
    q=0
    p=x
    for i in range(1,h+1):
        m=t+i
        A,B=raw[i]
        plus=(2*p==m)
        minus=(2*p==m+2)
        delta=A-raw[i-1][0]
        assert delta==((1<<(q-1)) if q and (plus or minus) else int(plus))
        assert B==((1<<q) if 2*p==m+1 else 0)
        if delta:bins[('+' if plus else '-',delta)]+=1
        q+=int(B>0)
        p=2*p if 2*p<=m else 2*p-m

def main():
    bins=Counter()
    for t in range(1,161):
        for x in range(1,t+1):
            test(t,x,256,bins)
        low=columns(t,1,256)
        upper=columns(t,t+1,256)
        assert all(a[1]==b[1] for a,b in zip(low[1:],upper[1:]))
        columns.cache_clear()
    print('12880 seeds x 256 steps. Primitive coefficient multiplicities by orientation:',dict(bins))
    print('160 complementary unit columns x 256 steps')
    print('PASS power and complement checks')
if __name__=='__main__':main()
