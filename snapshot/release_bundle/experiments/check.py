"""Independent finite checks, without floating-point comparisons for coding tests."""
from itertools import product
from math import log2

def history(w,h,m):
    B=1<<(h+1)
    X=1<<m
    target='1'+w+'1'
    P,C=1<<len(target),int(target,2)
    A=P*(X-B-3)//C
    t=A-m+((B-1-(A-m))%B)
    y=(t+1)//B
    assert X<=t and 1<=y<=t-(h+1)
    z=y
    for i in range(t-h,t+1):
        z=2*z%i
    assert z==1
    digits=''
    for i in range(1,m+len(target)+1):
        b,z=divmod(2*z,t+i)
        digits+=str(b)
        if i<=m+1+len(w): assert z>1
    assert digits=='0'*m+target and z>=len(w)+4
    return t,y,digits,z

def audit_history():
    n=0
    for h in range(9):
        for v in range(10):
            for word in product('01',repeat=v):
                history(''.join(word),h,h+2*v+10)
                n+=1
    print('excursions including empty words',n)
    print('sample t y bits final',history('0101',3,21))

def check_prices():
    # p=1/20 and 1-p on each word. The integer U for target 2/5
    # uses floor(log2(1/likelihood^5)) - 2*i. Strict drops imply low cost.
    count=0
    for n in range(1,14):
        for bits in product((0,1),repeat=n):
            p=min(sum(bits),n-sum(bits))
            cost=[0]
            probnum=[1]
            for i,b in enumerate(bits,1):
                probnum.append(probnum[-1]*(1 if b else 19))
                cost.append((20**(5*i)//probnum[-1]**5).bit_length()-1-2*i)
            peaks=[i for i in range(n) if max(cost[i+1:])<cost[i]]
            assert cost[0]-cost[n]<=2*len(peaks)
            for i in peaks:
                for j in range(i+1,n+1):
                    assert 20**(5*(j-i))<(probnum[j]//probnum[i])**5*4**(j-i)
            count+=1
    print('finite peak tests',count)
    h=lambda p:-p*log2(p)-(1-p)*log2(1-p)
    print('h(0.05)',h(.05),'mark fraction before edge terms',1-h(.05)/.4)
    a,b=0.,.5
    for _ in range(60):
        c=(a+b)/2
        if h(c)<.5:a=c
        else:b=c
    print('approximate entropy root',a,b)

if __name__=='__main__':
    audit_history()
    check_prices()
