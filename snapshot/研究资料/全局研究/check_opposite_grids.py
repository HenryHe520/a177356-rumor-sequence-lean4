"""Joint positive and negative translations and zero-value inputs.
Exact arithmetic, including a direct check on all small dyadic grids.
"""
from check_joint_reset import block, finish
from check_greedy_sum import choose_end, example, split, amount, verify


def reset(t):
    i=t+2
    h=2*t.bit_length()+3
    roots=list(range(i))
    out=[0,0]
    while len(roots)>1:
        assert h<=30
        w, r, _, _, d=block(i,roots,h)
        if not d:
            h+=3
            continue
        out+=w
        i+=h
        roots=r
    return out+finish(i,roots[0])


def evolve(t,r,digits):
    for i,e in enumerate(digits,t+1):
        a=2*r+e
        r=a-i*int(a>=i)
        assert 0<=r<=i+1
    return r


def tail(v,a):
    # Split a+1 as (a+1-f)+f with 0<f<1, both greedy suffixes
    # terminating at the common m.
    u=max(128,v+v.bit_length()+4)
    y=a+1
    pre=[]
    for i in range(v+1,u+1):
        b=int(2*y>i)
        y=2*y-i*b
        pre.append(b)
        assert 1<=y<=i
    cap=2 if u<512 else 3
    m, levels=choose_end(u,cap)
    left,right=split(example(u,m,y,cap,levels))
    X=amount(u,right)
    assert 0<X<(1<<(m-v))
    verify(v, X, [0]*(u-v)+right)
    verify(v, ((a+1)<<(m-v))-X, pre+left)
    return m,X


def greedy(t,value,m):
    q=[]
    for i in range(t+1,m+1):
        cost=i<<(m-i)
        b=int(value>=cost)
        q.append(b)
        value-=b*cost
    assert not value and q[-1]
    return q


def test(t):
    init=reset(t)
    s=t+len(init)
    second=reset(s)
    v=s+len(second)
    minus=[1-e for e in init]+second
    plus=[1-e for e in minus]
    a=evolve(s,0,plus[len(init):])
    for r in range(t+2):
        assert evolve(t,r,plus)==a
        assert evolve(t,r,minus)==0
    m,F=tail(v,a)
    h=m-t
    E=(int(''.join(map(str,plus)),2)+1)*(1<<(m-v))-F
    assert 0<E<(1<<h)
    for r in range(t+2):
        greedy(t,(r<<h)+E,m)
        greedy(t,((r+1)<<h)-E,m)
    # Decompose the extra prefix -1 with a nonnegative suffix.
    small=[int(ch) for ch in format(E,'0'+str(h)+'b')]
    beta=greedy(t,(1<<h)-E,m)
    c=1
    nonnegative=[]
    for i,(a0,b0) in enumerate(zip(small,beta),t+1):
        e=a0+i*b0
        c=2*c-e
        assert 0<=c<=i
        nonnegative.append(e)
    assert c==0 and nonnegative[-1]==m
    for x in range(t-1):
        y=x
        for i,e in enumerate([-1]+nonnegative,t):
            y=(2*y+e)%i
        assert y==0
    if t<=14:
        for k in range(1<<(t+1)):
            greedy(0,(k<<h)+E,m)
            greedy(0,((k+1)<<h)-E,m)
    print('t',t,'s',s,'v',v,'m',m,'common plus',a,
          'E='+str(E),'den=2^'+str(m), 'controls',t-1, flush=True)
    return m,E


if __name__=='__main__':
    for t in (4,9,14,24,48,96,192):
        test(t)
    print('OK')
