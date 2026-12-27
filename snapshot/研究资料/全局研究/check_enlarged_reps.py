"""Integer checks for the allowed representative intervals. No floating point."""
from collections import Counter
from random import Random

def successors(z, m, B):
    r = 2*z % m
    for y in (r, r-m, r+m):
        if -B <= y <= m+2+B and y not in (0, m+2):
            yield y, (2*z-y)//m

def check_escape():
    edges = 0
    for B in range(81):
        m = 65536+B
        for a in (0, 1):
            for u in range(-2*B-10, 2*B+11):
                z = a*(m+2)+u
                if not u or not -B <= z <= m+2+B:
                    continue
                for y, c in successors(z, m+1, B):
                    e = int(2*y > m+3)
                    d = y-e*(m+3)
                    assert d == 2*u+2*(a-e)
                    if abs(u) >= 2 and abs(d) == 2:
                        assert abs(u) == 2
                        assert (u,a,e) in ((2,0,1),(-2,1,0))
                        assert all(abs(yy-(m+4)*int(2*yy>m+4))>=4
                                   for yy,_ in successors(y,m+2,B))
                    assert abs(d) >= max(2,2*abs(u)-2)
                    edges += 1
    print("local edges",edges)

def check_block():
    rng = Random(1531)
    for k in (96, 128, 256, 512):
        M = 1 << k
        count = Counter()
        maximum = 0
        first = 0
        for trial in range(800):
            t = rng.randrange(4*k+1)
            s = M+t
            a = rng.randrange(20,k-4*(k.bit_length())-6)
            if trial%3==0:
                w = rng.randrange(1<<a,2<<a)
            else:
                w = rng.randrange(1,32,2)<<a
            B = (w-11)//3
            assert 2*B+10 < w and w*k**4 <= M
            y = w
            U = W = changes = 0
            seq = []
            for i in range(1,k+1):
                m=s+i
                opts = list(successors(y,m,B))
                if trial%3==1:
                    y,c = max(opts,key=lambda pair:abs(2*pair[0]-m-2))
                else:
                    y,c = rng.choice(opts)
                if c not in (0,1):
                    changes += 1
                seq.append(c)
                if (w<<i) <= M//2:
                    assert c==0
                if c:
                    assert (1<<(k-i)) < 2*w
                U += c<<(k-i)
                W += (k-i)*(c<<(k-i))
            w1 = m+2-y
            assert U+1==w
            assert w1==(t+k)*w-W+2
            l = w.bit_length()-1
            assert abs(W-U*l)<=12*w
            assert abs(w1-(t+k-l)*w)<=14*w
            assert w1 > 2*B+10
            for d in (1,2,3,6,9):
                h=k-l
                val = (w-(1<<l))<<d
                b,r=divmod(val,1<<l)
                if min(r,(1<<l)-r) >= 1<<(l-3):
                    assert seq[h-1]==1
                    assert seq[h:h+d]==[int(x) for x in format(b,'0%db'%d)]
                    first += 1
            count['all']+=1
            count['nonbinary'] += bool(changes)
            maximum=max(maximum,changes)
        print("block",k,"tested",count["all"],"with extra letters",
              count["nonbinary"],"maximum",maximum,"leading windows",first)

def check_walking():
    sample = []
    count = 0
    for c in range(3,257):
        x, z = 0, 3-c
        start = 1 if not z else None
        for m in range(2, 2001):
            x = (2*x+c)%m
            z = 3-c + (2*z+c-3)%m
            assert z==m+2-c-x
            if not z:
                start = start or m
            count += 1
        if c<=23:
            sample.append(start)
    assert sample == [1,2,8,32,6,8,38,38,48,16,384,174,24,34,16,120,26,26,680,680,None]
    print("shifted recurrences",count,"c=3..23 through m=2000",sample)
if __name__=='__main__':
    check_escape()
    check_block()
    check_walking()
