"""Actual short intervals, with direct checks against every forward start.
Larger h uses the exact backward tree, without the periodic approximation.
"""
from collections import Counter
from construct_window_controls import forward,weight
from fractions import Fraction

def back(m,z,H):
    rows=[z]
    for i in range(m+H,m,-1):
        rows=[(x+b)//2 for x in rows for b in (0,i)
              if not (x+b)%2 and (x+b)//2<i-1]
    return rows

def model3():
    w={}
    for s in range(8):
        count=0
        for i in range(8):
            a=sum(((i-j)%8==0)<<j for j in range(3))
            count+=sum(((s+i)*(x-a)-weight(x)+weight(a))%8==0
                       for x in range(1-a%2,8,2))
        w[s]=Fraction(count,8)
    assert Counter(w.values())=={Fraction(1,4):2,Fraction(1,2):4,Fraction(3,4):2}
    print('periodic rates',*(str(t) for t in w.values()))

def test(h,special=False):
    T=1<<(2*h)
    n=1<<h
    ys=[1,T//255] if not special else [0,1,T//3,(T//2)+1,T-1]
    counts=[[] for _ in ys]
    for m in range(T,T+n):
        if special:
            fw=Counter(forward(m,v,h,False)[0] for v in range(m))
        for y,C in zip(ys,counts):
            z,a=forward(m,y,h,False)
            if not special and h>=10:
                assert a==(n//255 if y!=1 else 0)
            rows=back(m,z,h)
            if special:
                assert fw[z]==len(rows)
                assert y in rows
            C.append(len(rows))
    if special:
        print('checked h, all forward inputs, targets',h,n*T+n*(n-1)//2,n*len(ys))
    else:
        for y,C in zip(ys,counts):
            mean=sum(C)/n
            var=sum(c*c for c in C)/n-mean**2
            print(h,'unit' if y==1 else 'period8',round(mean,7),round(var/h**2,8),round(n**-1*sum(c>=h/4 for c in C),7))
    return counts

def run():
    model3()
    for h in range(2,7):
        test(h,True)
    print('h, example, E(count), var(count/h), prob(count>=h/4)')
    for h in range(8,16):
        test(h)

if __name__=='__main__':run()
