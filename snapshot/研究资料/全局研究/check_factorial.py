"""Finite exact checks for the factorial expansion and the (3,4) graph."""
from fractions import Fraction as Q
from itertools import product

def pos(m,z):
    u=1+(2*z-1)%m
    return u,(2*z-u)//m

def factorial():
    checks=tops=0
    for t in range(10,65):
        for a in range(1,t+1):
            X={t:a}
            for m in range(t+1,t+28):
                X[m],_=pos(m,X[m-1])
            J=t+24
            # Two endpoint values for the terminal interval. All identities
            # and bounds below are affine in that value.
            for e in [Q(0),Q(X[J+3],(J+1)*(J+4))]:
                for j in range(J-1,t-3,-1):
                    m=j+3
                    ep=e
                    e=(X[m]-m*ep)/((j+1)*(j+4))
                    w=(X[m-1]+e)/m
                    wp=(X[m]+ep)/(m+1)
                    b=(2*X[m-1]-X[m])//m
                    assert 0<e<=Q(X[m],(j+1)*(j+4))
                    if j<J-1:
                        assert e<=Q(1,j+2)
                        assert (e<=Q(1,j+3))==(X[m]<m)
                    assert (j+1)*w+wp==X[m-1]-b and wp==2*w-e-b
                    assert m*w-X[m-1]==e and 0<w<1
                    assert 0<=wp<1 and ((j+1)*w+wp).denominator==1
                    checks+=1
                    tops+=int(X[m]==m)
    return checks,tops

def graph():
    edges={}
    for p,k in product(range(1,7),repeat=2):
        for b,c in product(range(2),repeat=2):
            q,h=2*p-k,2*k-3*b-4*c
            if 1<=q<=6 and 1<=h<=6:edges[p,k,b,c]=q,h
    def reaches(root,v):
        seen={v}
        while True:
            if root in seen:return True
            old=len(seen)
            seen.update({w for (p,k,b,c),w in edges.items() if (p,k) in seen})
            if old==len(seen):return False
    cycle={(p,k,b,c):w for (p,k,b,c),w in edges.items() if reaches((p,k),w)}
    A,B,C,D=(3,3),(3,2),(4,4),(4,5)
    assert cycle=={(*A,1,0):A,(*A,0,1):B,(*B,0,0):C,
                   (*C,0,1):C,(*C,1,0):D,(*D,1,1):A}
    path=[(v,v,(),()) for v in (A,B,C,D)]
    checked=0
    for n in range(1,16):
        path=[(v0,w,x+(b,),y+(c,)) for v0,v,x,y in path
              for (p,k,b,c),w in cycle.items() if (p,k)==v]
        words={x for _,_,x,_ in path}
        assert words=={x for x in product(range(2),repeat=n)
                       if not any(i!=j!=k for i,j,k in zip(x,x[1:],x[2:]))}
        for (p,k),(q,h),x,y in path:
            if y[:3]==(0,0,0):assert (p,k)==A
            if y[:3]==(1,1,1):assert (p,k)==C
            m=101
            z=45
            u=Q(m*k+2*p-3*z,4)
            for i,(b,c) in enumerate(zip(x,y),m+1):
                z=2*z-i*b
                u=2*u-i*c
                if i>=m+2:assert u.denominator==1
            assert 4*u+3*z==(m+n)*h+2*q
            checked+=1
    return len(cycle),checked

if __name__=='__main__':
    print("interval endpoints tested, upper representatives:",*factorial())
    print("cycle edges, graph paths tested:",*graph())
