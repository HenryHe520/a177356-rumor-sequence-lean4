"""Rational interval certificate for ratios of normalized boundary distances."""
from math import prod
from collections import Counter

def bigger(x,y):
    # x=(A/B)^(1/t), y=(C/D)^(1/u)
    a,b,t=x
    c,d,u=y
    return a**u*d**t > b**u*c**t

def box(a,b,d,limit):
    def visit(j,L,U,E):
        counts[j]+=1
        if j==limit:
            return
        # 1<=theta<=4, 1<=lambda<=2, 3/4<=u_{j+1}/u_j<=4/3
        for r in range(((2*(j*d+b)*4)//(3*d)).bit_length()):
            l,u=L,U
            for i in range(j,-1,-1):
                t=j-i+1
                z=(1<<(E[-1]+r-E[i]))*d**t
                P=prod(h*d+a for h in range(i,j+1))
                Q=prod(h*d+b for h in range(i,j+1))
                ll=(3*z,4*Q,t)
                uu=(4*z,3*P,t)
                if bigger(ll,l):l=ll
                if bigger(u,uu):u=uu
                if bigger(l,u):break
            else:
                visit(j+1,l,u,E+[E[-1]+r])
    counts=Counter()
    visit(0,(1,1,1),(2,1,1),[0])
    return counts

if __name__=="__main__":
    for d in (32,128):
        for f in (1,2,3):
            hit=Counter()
            for a in range(f*d,(f+1)*d):
                hit.update(box(a,a+1,d,7))
            print('d',d,'theta interval',f,f+1,'counts by length',[hit[j] for j in range(8)])
            assert not hit[7]
