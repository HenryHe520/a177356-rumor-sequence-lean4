"""Independent signed suffix DP, carry construction, and direct modular replay."""
from itertools import product
from collections import Counter
import numpy as np
import check_greedy_sum as positive

def signed(u,n,R):
    # W_i is indexed by W_i+i.  Index 0 is unused. At step i go
    # to 2W - i*eta, enforcing strictness even inside a group.
    p=np.full(2*n,99,dtype=np.int16)
    p[n]=0
    data=[]
    for i in range(n,u,-1):
        cur=np.full(2*i-2,99,dtype=np.int16)
        choose=np.full(len(cur),9,dtype=np.int8)
        x=np.arange(-i+2,i-1,dtype=np.int32)
        for z in [0,1,-1]:
            y=2*x-i*z
            ok=abs(y)<i
            idx=x[ok]+i-1
            a=p[y[ok]+i]
            b=a+1 if z==-1 else np.where(a<=R,0,99)
            sel=(b<=R)&(b<cur[idx])
            cur[idx[sel]]=b[sel]
            choose[idx[sel]]=z
        data.append(choose)
        p=cur
    return p,data[::-1]

def brute():
    check=0
    for u in range(2,10):
        for R in (1,2,3):
            for b in range(1,8):
                n=u+b
                p,tab=signed(u,n,R)
                good=set()
                for z in product((-1,0,1),repeat=b):
                    if '-'*(R+1) in ''.join('-' if d==-1 else '.' for d in z):
                        continue
                    w=0
                    for i,e in zip(range(n,u,-1),reversed(z)):
                        a=w+i*e
                        if a%2 or abs(a)>=2*i-2:break
                        w=a//2
                    else:good.add(w)
                assert good=={w for w in range(1-u,u) if p[u+w]<=R}
                check+=2*u-1
    print("signed states checked by enumeration",check)

def large(i,p):
    # two generally nonconsecutive letters determined before any inputs
    z=i-i//(55+((i*13+7*p)%54))
    return z-((z-p)%2)

def prev(i,c,k,clip=True):
    if k:e=large(i,c%2)
    else:e=2*max(3 if clip else 0,(c+1)//2)-c
    assert (e+c)%2==0 and (e in [0,1,2,3] or e==large(i,e%2))
    return (c+e)//2,e

def windows(s,R):
    h=(4*s).bit_length()+2
    u=s+h
    n=(u+5*u.bit_length()+1)//2*2
    while True:
        p,tab=signed(u,n,R)
        if np.all(p[u:]<=R):
            return u,n,tab
        n+=2
        assert n<u+300

def control(s,w,R,window):
    u,n,tab=window
    q=w
    k=[0]*(u-s)
    goal=[]
    for i in range(s+1,u+1):
        q=(2*q)%i
        goal.append(q)
    run=0
    signs=[]
    for i,row in enumerate(tab,u+1):
        z=int(row[q+i-1])
        assert abs(z)<=1
        k.append(int(z<=0))
        run=run+1 if z==-1 else 0
        signs.append(z)
        q=2*q-i*z
        goal.append(q)
        assert abs(q)<i and run<=R
    assert q==0
    goal.extend([0,0])
    k.extend([0,1])
    out=[]
    c=3
    for i,bit in zip(range(n+2,s,-1),reversed(k)):
        c,e=prev(i,c,bit)
        out.append(e)
    assert c==3
    c=3
    x=s-1-w
    anchor=s-1
    for i,e,target in zip(range(s+1,n+3),reversed(out),goal):
        c=2*c-e
        x=(2*x+e)%i
        anchor=(2*anchor+e)%i
        assert 3<=c<=i and target==i+2-x-c and anchor+c==i+2
    assert c==3 and x==n+1
    return out[::-1],signs.count(-1)

def last(s,R):
    h=(4*s).bit_length()+2
    v=s+h+1
    u=v+h
    m,levels=positive.choose_end(u,R)
    y=2
    for i in range(v+1,u+1):y=1+(2*y-1)%i
    b=positive.example(u,m,y,R,levels)
    out=[]
    c=0
    for i,d in zip(range(m,v,-1),reversed([0]*h+b)):
        c,e=prev(i,c,d>0,False)
        out.append(e)
    assert c==1
    for i in range(v,s,-1):
        c,e=prev(i,c,i==v)
        out.append(e)
    assert c==3
    return out[::-1]

def first(t,choice):
    s=t+1+len(choice)+(4*t).bit_length()
    c=3
    out=[]
    for i,k in zip(range(s,t+1,-1),list(choice)+[0]*(4*t).bit_length()):
        c,e=prev(i,c,int(k==2),False)
        if k==1:
            c+=1
            e+=2
        out.append(e)
    assert c==1
    return [-1]+out[::-1]

def forward(t,code):
    x=np.arange(t,dtype=np.int64)
    c=0
    for i,e in enumerate(code,t+1):
        if i==t+1:assert e==-1
        else:assert e in {0,1,2,3,large(i,0),large(i,1)} and 0<=e<i
        c=2*c-e
        x=(2*x+e)%i
    return c,x

def check(t,R):
    starter=first(t,(2,0,1,1,2,2,0))
    s=t+len(starter)
    win=windows(s,R)
    count=Counter()
    for w in range(s):
        out,neg=control(s,w,R,win)
        count[neg]+=1
    c,x=forward(t,starter)
    assert c==3
    code=starter.copy()
    cores=0
    shifts=0
    while np.any(x!=s-1):
        before=len(x[x==s-1])
        w=int(s-1-np.min(x))
        out,neg=control(s,w,R,windows(s,R))
        shifts+=neg
        for i,e in enumerate(out,s+1):
            x=(2*x+e)%i
        s+=len(out)
        assert len(x[x==s-1])>before
        code.extend(out)
        cores+=1
    code.extend(last(s,R))
    c,y=forward(t,code)
    assert c==0 and np.all(y==0)
    assert sum(e<<(len(code)-i-1) for i,e in enumerate(code))==0
    print("t",t,"single transfer cases",sum(count.values()),
          "negative sign used",sum(count.values())-count[0],
          "cores",cores,"negative signs in cores",shifts,
          "m",t+len(code),"number of large letters",sum(e>=4 for e in code),
          "all zero",len(y))

if __name__=="__main__":
    brute()
    s={tuple(first(512,c)) for c in product(range(3),repeat=7)}
    assert len(s)==3**7 and all(forward(512,j)[0]==3 for j in s)
    print("different prefix words with carry 3",len(s))
    for t in [512,789,1024,2035,4096,8192]:
        check(t,2)
