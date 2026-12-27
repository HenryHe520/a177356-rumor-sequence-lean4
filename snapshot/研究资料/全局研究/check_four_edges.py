"""Exact rational endpoint bounds for four windows. No floating point."""
from fractions import Fraction as F
from itertools import product

beta=F(1516767545374441,10**15)
assert 1<beta<2 and beta**1000<2**601
B={2:F(1)}
for j in range(2,6):B[j+1]=B[j]-beta**(-j)
assert B[5]>0>B[6]


def show(s,bound):
    x=F(int(s,2),1<<len(s))
    y=x+F(1,1<<len(s))
    assert y<bound and int(x*10**32)==int(y*10**32)
    print("bits",s[:60],"length",len(s),"value","0."+str(int(x*10**32)).zfill(32),
          "strict upper",bound)


def ordinary(n):
    x=F(1)
    word=""
    for j in range(n):
        assert x and -1<=x<=1
        word+="0" if x>0 else "1"
        x=beta*x-(1 if x>0 else -1)
    show(word,F(151174,10**6))
    return word


def isolated(n):
    x=F(0)
    runs=[]
    for j in range(n):
        assert 0<=x<1 and x not in B.values()
        r=next(a for a in range(2,6) if x>B[a+1])
        x=beta**r*(B[r]-x)
        assert 0<x<1
        runs.append(r)
    show("".join(str(j%2)*r for j,r in enumerate(runs)),F(24956,10**6))
    return runs


def sweep():
    a=ordinary(160)
    u=isolated(60)
    print("run lengths",u[:26])
    # Independently check finite coding by forward image intervals.
    tests=0
    for typ in [0,1]:
        letters=[0,1] if typ==0 else [2,3,4,5]
        depth=12 if typ==0 else 6
        def visit(word,lo,hi):
            nonlocal tests
            tests+=1
            if typ==0:
                s="".join(map(str,word))
                admitted=all(a[:len(s)-i]<=s[i:]<="".join(str(1-int(c)) for c in a[:len(s)-i]) for i in range(len(s)))
            else:
                admitted=True
                for i in range(len(word)):
                    for j,v in enumerate(word[i:]):
                        if v!=u[j]:
                            if (-1)**j*(v-u[j])>0:admitted=False
                            break
            assert admitted==(lo<=hi)
            if len(word)==depth:return
            for r in letters:
                if lo>hi:visit(word+[r],1,0)
                elif typ==0:
                    if r==0:visit(word+[0],beta*max(0,lo)-1,beta*hi-1)
                    else:visit(word+[1],beta*lo+1,beta*min(hi,0)+1)
                else:
                    visit(word+[r],beta**r*(B[r]-min(B[r],hi)),beta**r*(B[r]-max(B[r+1],lo)))
        visit([],F(-1+typ),F(1))
    print("checked",tests,"closed cylinders, including two empty words")


if __name__=="__main__":
    sweep()
