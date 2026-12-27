"""Full parity classes at multiples of 2^(k+1). No random orbit model."""
import itertools
from collections import Counter
from random import Random

def weighted(k):
    P=[0]
    for i in range(1,k+1):
        P=[2*x+i*b for x in P for b in (0,1)]
    return P

def check(k,q,e,parity):
    M=1<<(k+1)
    S=q*M
    E=0
    for b in e:E=2*E+b
    p=Counter(weighted(k))
    A=Counter()
    for x in range(parity,S,2):
        z=x
        for j,b in enumerate(e,1):
            z=(2*z+b)%(S+j)
        A[z]+=1
    loss=0
    for z in range(S+k):
        f=p[(E+(M//2)*parity-z)%M]
        assert f>=A[z]
        loss+=f-A[z]
    assert loss==sum(p[(E+(M//2)*parity-z)%M] for z in range(k))
    assert abs(len(A)-q*len(p))<=loss+k
    return loss

def exact(k,q):
    M=1<<(k+1)
    S=q*M
    F=weighted(k)
    A=Counter()
    for p,f in enumerate(F):
        for l in range(1,q+1):
            y=2*(q*p+l)
            w=0
            for j in range(1,k+1):
                b,y=divmod(2*y,S+j)
                w=2*w+b
                assert j+2<=y<=S
            assert w==p and y==M*l-f
            A[y]+=1
    assert Counter(A.values())==Counter({v:q*c for v,c in Counter(Counter(F).values()).items()})
    return S//2

def main():
    tested=largest=changed=0
    for k in range(1,6):
        for q in (1,2,3):
            for e in itertools.product(range(4),repeat=k):
                for p in (0,1):
                    loss=check(k,q,e,p)
                    largest=max(largest,loss)
                    changed+=int(loss!=0)
                    tested+=1
    prng=Random(177356150)
    for _ in range(40):
        k=prng.randint(6,11)
        loss=check(k,prng.randint(1,6),[prng.randrange(4) for j in range(k)],prng.randrange(2))
        tested+=1
        largest=max(largest,loss)
        changed+=int(loss!=0)
    print('arbitrary input tables,changed,max deficit',tested,changed,largest)
    print('exact positive even orbits',sum(exact(k,q) for k in range(1,14) for q in (1,2,3,5)))
    for k in [6,9,12,15,18]:
        V=Counter(weighted(k))
        print('k,distinct,odd classes,max size,k*distinct/2^k',k,len(V),
              sum(c%2 for c in V.values()),max(V.values()),k*len(V)/2**k)
if __name__=='__main__':main()
