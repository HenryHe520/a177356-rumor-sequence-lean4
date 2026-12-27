"""Integer checks of the beta endpoint, suffix test, and two-orbit phase."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
from functools import lru_cache
import re

D=1<<512
lo=D
hi=2*D
while hi>lo+1:
    m=(lo+hi)//2
    if m**5<8*D**5:lo=m
    else:hi=m
assert lo**5<8*D**5<hi**5
LB=[lo**j*D**(4-j) for j in range(5)]
UB=[hi**j*D**(4-j) for j in range(5)]
@lru_cache(None)
def sign(x):
    if not any(x):return 0
    a=sum(u*(l if u>=0 else h) for u,l,h in zip(x,LB,UB))
    b=sum(u*(h if u>=0 else l) for u,l,h in zip(x,LB,UB))
    assert a*b>0
    return 1 if a>0 else -1

one=(1,0,0,0,0);minus=(-1,0,0,0,0);zero=(0,)*5
def T(x,s):
    return (8*x[4]-s,*x[:4])

def endpoint(n):
    x=one;w=''
    for j in range(n):
        s=sign(x);assert s
        w+='0' if s==1 else '1'
        x=T(x,s)
    return w

def validate_words(w,h):
    cases=0
    for t in range(1,h+1):
        lb=w[:t]; ub=''.join(str(1-int(x)) for x in lb)
        start=(minus,one)
        count=0
        for a in product('01',repeat=t):
            u=''.join(a)
            admissible=all(lb[:j]<=u[-j:]<=ub[:j] for j in range(1,t+1))
            x,y=start
            for dig in u:
                if dig=='0':
                    if sign(y)<0:break
                    x,y=T(x if sign(x)>0 else zero,1),T(y,1)
                else:
                    if sign(x)>0:break
                    x,y=T(x,-1),T(y if sign(y)<0 else zero,-1)
            else:
                assert admissible
                count+=1;cases+=1
                continue
            assert not admissible
            cases+=1
        print('length',t,'words',count)
    print('suffix tests',cases)

def check_pairs():
    pairs=0;steps=0
    for b in range(3,96,2):
        p=1
        while pow(2,p,b)!=1:p+=1
        d=(1<<p)-1
        for a in range(1,b):
            if gcd(a,b)>1:continue
            y=F(a,b);x=d*a//b
            t=sum((p-j)*(x&(1<<j)) for j in range(p))
            rho=F(t,d)+F(p*x,d*d)
            assert d*rho%1==p*y%1
            for u in (-1,0,1,b+3):
                z=-u*y-rho
                assert (d*z+p*y)%1==0
                for j in range(3):
                    v=(1<<j)*z
                    for i in range(4):
                        assert ((1<<(j+i*p))*z-v+(1<<j)*i*p*y)%1==0
                        steps+=1
                pairs+=1
    print('rational cases',pairs,'progression identities',steps)

def links():
    docs=['多项式大小的奇分母与相邻两窗的靠边比例','三个短窗口内正比例地越过五分之三对应的边界']
    root=Path(__file__).parent
    for f in docs:
        s=(root/(f+'.md')).read_text(encoding='utf8')
        assert s.count('$$')%2==0 and s.count('$')%2==0
        for name in re.findall(r'\]\(([^)]+)\)',s):
            if '://' not in name:assert (root/name).exists(),name

if __name__=='__main__':
    w=endpoint(180)
    a=F(int(w,2),1<<len(w));b=a+F(1,1<<len(w))
    p=48
    v=int(a*10**p)
    assert v==int(b*10**p)
    print('c* first digits','0.'+str(v))
    print('180-bit enclosure',a,b)
    assert F(2,15)<a<b<F('0.1511962')<F(9909,65537)
    print('delta vs prior >',F(9909,65537)-b)
    validate_words(w,16)
    check_pairs()
    links()
    print('OK')
