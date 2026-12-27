"""Compare odd-word congruences with the positive root and its reflection."""
from collections import Counter

def height_check():
    cells=0
    for m in range(1,20):
        sums=[0]
        for i in range(m):
            sums+= [x+((m-i)<<i) for x in sums]
        for h in range(1,m+1):
            t=m-h
            starts=Counter(range(1,t+2))
            for layer in range(t+1,m):
                new=Counter()
                for z,d in starts.items():
                    for b in (0,1):
                        v=2*z-layer*b
                        if 1<=v<=layer+1:
                            new[v]+=d
                starts=new
            powers=Counter(-sums[u]%(1<<h) for u in range(1,1<<h,2))
            fold=Counter()
            for z,d in starts.items():
                fold[abs(2*z-m-1)]+=d
            for r in range(m+2):
                cells+=1
                val=fold[abs(r-1)]
                if r!=1:val//=2
                assert powers[r%(1<<h)]==val
            assert powers[0]==powers[2%(1<<h)]
        assert all((v+r)%(1<<(m+1)) for v in sums[1::2] for r in range(m+2))
    print('odd history cells checked',cells)
if __name__=='__main__':
    height_check()
