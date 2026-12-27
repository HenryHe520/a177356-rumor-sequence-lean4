"""Direct quotient recurrences for the two-layer reflection tests."""
from collections import Counter


def run(start, x, stop):
    for j in range(start+1,stop+1):
        x=(2*x)%j
    return x


def edge(a,x,t):
    assert 0<x<a and not x%2
    return run(a,x,t),run(a,a-x,t)


def check_short():
    counts=Counter()
    for m in range(1,1025):
        n=2*m+1
        for k in range(1,m+1):
            x=n-k
            if x%2:
                x+=n
            assert edge(2*n,2*k,2*n)==(2*k,2*(n-k))
            assert edge(2*n-1,x,2*n)==(2*(n-k),2*k-2)
            counts["adjacent"]+=1
    for h in range(6,2050,4):
        n=h-1
        t=2*h
        inverse={}
        for k in range(n):
            v=run(t-2,2*k,t)
            assert v%2==0 and v//2 not in inverse
            assert v//2==(4*k+(k>=h//2))%h
            inverse[v//2]=k
        assert set(range(h))-set(inverse)=={h-3}
        # Finite survival marking pulled back from ten more even layers.
        survives=[int(run(t,2*p,t+20)>0) for p in range(h)]
        for parity,step,lo,sp in [('even',3,4,1),('odd',6,8,2)]:
            for p in range(lo,h,sp):
                if parity=='even':
                    mid=h-p
                    e1=edge(t,2*p,t)
                    e2=edge(t-2,2*inverse[mid],t)
                else:
                    mid=h-1-p
                    k=inverse[mid]
                    e1=edge(t-1,p,t)
                    e2=edge(t-3,k if k%2==0 else k+n,t)
                assert e1==(2*p,2*mid) and e2==(2*mid,2*(p-step))
                counts[parity]+=1
                if survives[p]>survives[p-step]:
                    slot=1 if survives[mid]==0 else 2
                    counts[parity+'_finite_drop_'+str(slot)]+=1
    for typ in ['even','odd']:
        for it in [1,2]:
            assert counts[typ+'_finite_drop_'+str(it)]>0
    print('reflections',dict(counts))


def check_pairs():
    count=Counter()
    for a in range(5,550):
        for H in range(1,10):
            m=a+H
            gap=m+2-(2<<(H))
            if gap<=1:
                continue
            pairs={}
            for x in range(1,a):
                z=run(a,x,m)
                if not 0<z<gap:
                    continue
                y=run(a,a-x,m)
                assert z+y==gap and y>0
                if z in pairs:
                    assert pairs[z]==y
                    count['repeats']+=1
                pairs[z]=y
                count['interior']+=1
    print('complementary pairs',dict(count))


def greedy(num,power,stop):
    # All weights and the input use a single common denominator.
    rest=num<<(stop-power)
    word=[]
    for j in range(3,stop+1):
        w=(2*j)<<(stop-j)
        if rest>=w:
            rest-=w
            word.append(j)
    return word,rest


def check_greedy():
    cases=0
    for a in range(3,201):
        for x in range(a):
            stop=a+43
            w,r=greedy(2*x,a,stop)
            assert not w or w[0]>a
            assert r==2*run(a,x,stop)
            cases+=1
        if a>=5:
            w,r=greedy(4*a,a,a+43)
            assert w[0]==a-1
            assert r==2*run(a-1,1,a+43)
    print('greedy initial values',cases,'single digit doubles',200-4)


if __name__=='__main__':
    check_short()
    check_pairs()
    check_greedy()
