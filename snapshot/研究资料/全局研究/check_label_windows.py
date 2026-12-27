"""Actual integer rows vs equal-endpoint windows, with no sampling."""
from collections import Counter
from fractions import Fraction


def endpoint(t,h):
    a=list(range(1,t+1))
    for n in range(t+1,t+h+1):
        a=[(2*y)%n for y in a]
    return a


def measure(a,w,step):
    u=Counter()
    discrepancies=0
    s=len(a)
    for i,z in enumerate(a):
        word=tuple(a[i+step*j] if 0<=i+step*j<s else -1 for j in range(-w,w+1))
        u[word]+=1
        if word!=tuple(z+stride*j for j in range(-w,w+1)):
            discrepancies+=1
            assert z<stride*w+1 or z>term-stride*w-stride//step
    return u,discrepancies


def variation(a,b):
    na=a.total()
    nb=b.total()
    return Fraction(sum(abs(x*nb-b[y]*na) for y,x in a.items())+
                    sum(x*na for y,x in b.items() if y not in a),2*na*nb)


if __name__=="__main__":
    count=0
    evaluations=0
    equal=0
    for t in [*range(25,54),100,173,299,1041,2091]:
        for H in range(1,8):
            term=t+H
            stride=1<<H
            a=endpoint(t,H)
            for W in (0,1,2,7):
                A0=Counter(a)
                A,ea=measure(a,W,1)
                for g in range(H):
                    b=endpoint(t+g,H-g)
                    B0=Counter(b)
                    B,eb=measure(b,W,1<<g)
                    extra=variation(A,B)-variation(A0,B0)
                    assert 0<=extra<=Fraction(ea,t)+Fraction(eb,t+g)
                    count+=1
                    evaluations+=t+t+g
                    equal+=int(extra==0)
    print("paired window distributions",count,"row entries",evaluations,
          "exactly equal TV to central comparison",equal)
