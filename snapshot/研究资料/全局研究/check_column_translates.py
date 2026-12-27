from math import gcd,lcm,prod,isqrt


def shared(l,r):
    return [gcd(i,lcm(*range(l,i),*range(i+1,r+1))) for i in range(l,r+1)]


def check(l,r,b):
    a=r-l+1
    Q=lcm(*range(1,a))
    assert gcd(l-1,Q)==1
    candidates=[]
    for j in range(l,r+1):
        d=shared(j,r)
        if d[0]>1 and all(b%x for x in d[1:]):
            candidates.append(j)
    assert candidates==[l]
    d=shared(l,r)
    assert all(Q%x==0 for x in d)
    if b==2:
        assert d[17]==17 and [j for j,w in enumerate(d) if w%17==0]==[0,17]
    else:
        assert gcd(b,d[0])==1
    k=1
    while True:
        p=l-1+k*Q
        if all(p%j for j in range(2,isqrt(p)+1)):
            break
        k+=1
    assert shared(p+1,p+a)==d
    print('b',b,'first',l,'last',r,'Q',Q,'unique start',candidates[0],
          'first positive shift k',k,'prime',p,'new last',p+a,flush=True)


for b in (1,17,19):
    check(2184,2200,b)
check(160018722,160018752,2)
