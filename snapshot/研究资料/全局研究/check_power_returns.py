"""Compare all new events after reduction to the four explicit possibilities."""
from construct_window_controls import weight
from random import Random
from collections import Counter
cases=[(0,0,1),(-1,1,1),(-2,2,1),(0,2,3)]
def candidates(n,H,m,y):
    M=1<<n
    out=[]
    for d,z,D in cases:
        t=M+d
        if not m<t<=m+H*n:continue
        j=(t-m-1)//n
        h=(j+1)*n-(t-m)
        c=h+d
        w=y
        for i in range(j):
            w=((j-i)*n-c)*w+weight(w)
        if w==D<<h:out.append((t,z,j,D))
    return sorted(out)

def one(n,H,m,y):
    X=y
    actual=[]
    for t in range(m+1,m+H*n+1):
        b,X=divmod(X*2,t)
        if b and X<=2:
            actual.append((t,X))
        if X==0:break
    C=candidates(n,H,m,y)
    assert [(t,z) for t,z,j,D in C]==actual,(n,H,m,y,C,actual)
    return t-m,[(z,D,j) for t,z,j,D in C]

def run():
    rng=Random(177360)
    sums=Counter()
    paths=steps=0
    for n in [16,21,26,31,37,44,50,59,64,75,89,105,127,129,166,190,233,256]:
        M=1<<n
        for y in range(1,32):
            H=1
            while 10*(10*(H+1)*n)**(H+1)*y<M:H+=1
            if 10*(10*H*n)**H*y>=M:continue
            if n<70:
                offsets=range(-H*n,H*n+1)
            else:
                offsets=set(rng.randint(-H*n,H*n) for _ in range(20))
                for j in range(H):
                    offsets.update(-(j+1)*n+c for c in range(-2, min(n,4+(j+1)*4)) if abs(-(j+1)*n+c)<=H*n)
            for d in offsets:
                r,hits=one(n,H,M+d,y)
                paths+=1
                steps+=r
                sums.update(hits)
    print("histories",paths,"actual steps",steps,"hits by (remainder, last odd word, completed segments)")
    for k,v in sorted(sums.items()):print(k,v)
    assert {(z,D) for z,D,j in sums}=={(0,1),(1,1),(2,1),(2,3)}
if __name__=='__main__':run()
