"""Labelled positions in the matrix and the one-step increment."""
from collections import Counter
from random import Random
from check_switches import words,e
import numpy as np


def symbol(x,y,prev):
    if x==y:return 0,prev
    return 1+int(x-y!=prev),x-y


def stats(x,y,h,prev):
    u=[]
    for i in range(h):
        kind,prev=symbol(x>>i&1,y>>i&1,prev)
        u.append(kind)
    return u


def matches(A,C):
    return all(A[i]==v for i,v in C.items())


def evaluate(x,y,h,prev,z,w,C):
    A=stats(x,y,h,prev)
    return z**A.count(2)*w**(len(A)-A.count(0))*matches(A,C)


def mat(x,z,w,label):
    f=e(x)
    L=np.eye(2)*(label in [None,0])/2**.5
    return L+w/2*np.array([[f*(label in [None,1]),z*f.conjugate()*(label in [None,2])],
                             [z*f*(label in [None,2]),f.conjugate()*(label in [None,1])]])


rng=Random(2851)
count=0
for b in range(1,7):
    m=1<<b
    W=words(b)
    for _ in range(16):
        j=rng.randrange(1,m,2)
        s=rng.randrange(m)
        C={i:rng.randrange(3) for i in rng.sample(range(b),rng.randint(1,b))}
        z,w=e(rng.random()),e(rng.random())
        P=np.eye(2)
        for i in range(b):
            P=P@mat(j*(s-i)*(1<<i)/m,z,w,C.get(i))
        pred=2**(-b/2)*(P@np.ones(2))
        for k in range(2):
            actual=sum(e(j*(s*(x-y)-W[x]+W[y])/m)*evaluate(x,y,b,1-2*k,z,w*2**.5,C)
                  for x in range(m) for y in range(m))/m**2
            assert abs(actual-pred[k])<2e-10
            count+=1
print('marked matrix products',count,'ok')
