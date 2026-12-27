"""Independent checks of every integer in the two smaller sample intervals."""
from pathlib import Path
def check(log):
    rows=Path(log).read_text(encoding="utf-8-sig").splitlines()
    for j in range(1,len(rows),3):
        meta=rows[j].split()
        n,a,L,b,h=(int(meta[i]) for i in [1,3,5,7,9])
        if n>128:
            continue
        M=2**n
        S=M+a-L
        T=M+a+b*n
        specs=rows[j+1].split()
        U=int(specs[1])
        R=list(map(int,specs[3:]))
        lo,hi=map(int,rows[j+2].split()[3:5])
        distinct=set()
        for z0 in range(lo,hi+1):
            x=z0
            word=0
            start=x
            for m in range(S+1,T+1):
                bit,x=divmod(2*x,m)
                assert 2<x<m
                word=(word<<1)+bit
                if m==S+L:
                    assert word==U
                    word=0
                    start=x
                elif m>S+L and (m-S-L)%n==0:
                    assert start-word==R[(m-S-L)//n-1]
                    word=0
                    start=x
            distinct.add(x)
        print(n,hi-lo+1,"starting residues passed, distinct endpoints",len(distinct))
if __name__=="__main__":
    check("construct_window_controls_fast.log")
