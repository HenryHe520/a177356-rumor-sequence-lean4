"""Produce exact simultaneous translations; compare integer greedy expansions."""
from collections import Counter
from itertools import product


def next_state(z,e,n):
    d=2*z+e
    return d-n*(d>=n)


def join(a,b,t):
    assert 0<=a<b<t
    states={(a,b):0}
    for i in range(t+1,2*t+200):
        nxt={}
        for (u,v),q in states.items():
            for e in [0,1]:
                x=(2*u+e)%i
                y=(2*v+e)%i
                if x==y:
                    return format(2*q+e,'0%db'%(i-t))
                if y<x: x,y=y,x
                nxt.setdefault((x,y),2*q+e)
        states=nxt
    raise ValueError((a,b,t))


def to_zero(a,t):
    states={a:0}
    for i in range(t+1,2*t+200):
        nxt={}
        for x,q in states.items():
            for e in [0,1]:
                y=(2*x+e)%i
                if y==0 and 2*q+e:
                    return format(2*q+e,'0%db'%(i-t))
                nxt.setdefault(y,2*q+e)
        states=nxt
    raise ValueError((a,t))


def check_word(t,N,side):
    assert N>t+2
    group=list(range(t+2))
    e=int(side=='left')
    for i in range(t+1,N+1):
        group=[next_state(v,e,i) for v in group]
    old=sorted(set(group))
    i=N
    tail=''
    while True:
        q=sorted(set(group))
        if q==[0] and int(tail or '0',2)>0: break
        if q[-1]>=i:
            word='00'
        elif len(q)>1:
            word=join(q[0],q[1],i)
        else:
            word=to_zero(q[0],i)
        tail+=word
        for z in word:
            i+=1
            group=[next_state(v,int(z),i) for v in group]
    m=i
    shift=int(tail,2)
    if side=='left': shift-=1<<len(tail)
    assert 0<abs(shift)<1<<(m-N) and not any(group)
    # Direct integer check on each possible residual at the grid depth,
    # ignoring the intermediate input-bit construction.
    for v in range(t+2):
        s=(v<<(m-t))+shift+(int(side=='left')<<(m-t))
        for j in range(t+1,m+1):
            w=j<<(m-j)
            if s>=w: s-=w
        assert s==0
    if t<=18:
        # Read every unshifted grid point, group by its exact prefix residual.
        cover=Counter()
        for k in range(1<<(t+1)):
            s=k
            for j in range(1,t+1):
                w=j<<(t-j)
                if s>=w: s-=w
            assert 0<=s<=t+1
            cover[s]+=1
        assert sum(cover.values())==1<<(t+1)
        if side=='right':
            unshifted=sum(a for v,a in cover.items() if after_zero(t,v,m)!=0)
        else:
            unshifted='-'
        grid=len(cover)
    else:
        grid='all-possible'
        unshifted='-'
    print(t,N,side,old,m,shift,tail,grid,unshifted,flush=True)


def after_zero(t,v,m):
    for j in range(t+1,m+1):
        v=next_state(v,0,j)
    return v


def branches():
    cnt=0
    for t in range(4,17):
        for r in (0,1,t,t+1):
            x=min(r,t+1-r)
            for w in product((0,1),repeat=10):
                a=r
                b=x
                for j,e in enumerate(w,t+1):
                    z=2*a+e
                    y=2*b+(e if r==x else 1-e)
                    assert (z in (j,j+1))==(y in (j,j+1))
                    if z in (j,j+1):
                        assert sorted((z,z-j)) in ([0,j],[1,j+1])
                        break
                    a=z-j*(z>=j)
                    b=y%j
                    assert a==(b if r==x else j+1-b)
                cnt+=1
    print('Exact first-branch comparisons',cnt,flush=True)


if __name__=='__main__':
    branches()
    print('t N direction residuals_at_N m numerator_over_2^m tail_from_N+1 occupied_rows unshifted_unfinished_at_m')
    for t,N in [(12,128),(18,192),(20,256),(32,300),(71,512),(144,1024)]:
        for side in ('right','left'):
            check_word(t,N,side)
