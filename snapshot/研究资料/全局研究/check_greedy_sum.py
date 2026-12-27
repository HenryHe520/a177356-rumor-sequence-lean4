"""Multiplicities 0,1,2 and splitting into two exact finite greedy words.
All displayed checks use integer arithmetic.  The backward program does
not use the mixing estimates or the centered construction in the proof.
"""
import itertools
import numpy as np


def table(u, m, cap):
    # Each layer stores the minimum leading run of twos in an admissible
    # suffix.  At time m-1 insist that the last step uses two copies.
    assert 1 <= cap < 20 and m > u
    fail = 99
    levels = [np.full(2*m+2, fail, dtype=np.int16)]
    levels[0][m] = 1
    for i in range(m-1, u, -1):
        prev = levels[-1]
        cur = np.full(2*i+2, fail, dtype=np.int16)
        x = np.arange(1, len(cur), dtype=np.int64)
        for a in (0, 1, 2):
            y = 2*x - i*a
            possible = (y > 0) & (y < len(prev))
            z = x[possible]
            v = prev[y[possible]]
            if a == 2:
                z = z[v < cap]
                cur[z] = np.minimum(cur[z], prev[2*z-2*i]+1)
            else:
                cur[z[v <= cap]] = 0
        levels.append(cur)
    return levels[::-1]


def choose_end(u, cap, maxh=360):
    for m in range(u+1, u+maxh+1):
        if m%2:continue
        levels = table(u,m,cap)
        if np.all(levels[0][1:u+2] <= cap):
            return m, levels
    raise RuntimeError((u, cap, maxh))


def example(u,m,r,cap,levels):
    a = []
    y = r
    for i in range(u+1, m):
        current, future = levels[i-u-1:i-u+1]
        for b in (0,1,2):
            z = 2*y-i*b
            if not (0 < z < len(future)) or future[z] > cap:continue
            if (int(future[z])+1 if b == 2 else 0) == current[y]:
                a.append(b)
                y = z
                break
        else: raise AssertionError((i,y))
    assert y == m
    a.append(2)
    assert ('2'*(cap+1)) not in ''.join(map(str,a))
    assert sum((i*b)<<(m-i) for i,b in enumerate(a,u+1)) == r<<(m-u)
    return a


def split(a):
    left, right, flip = [], [], 0
    for c in a:
        if c==1:
            flip ^= 1
            left.append(flip)
            right.append(1-flip)
        else:
            left.append(c//2)
            right.append(c//2)
    assert left[-1]==right[-1]==1
    return left,right


def amount(start, bits):
    total=0
    for j,b in enumerate(bits,start+1):
        total=2*total+j*b
    return total


def verify(start, value, w):
    m=start+len(w)
    assert w[-1]==1
    for i,b in enumerate(w,start+1):
        part=i<<(m-i)
        assert b==(value>=part)
        value-=b*part
    assert value==0


def tiny():
    nw=0
    for u in range(3, 13):
        for h in range(1, 10):
            m=u+h
            for cap in (1,2,3):
                expected=[99]*(2*u+4)
                for a in itertools.product((0,1,2),repeat=h-1):
                    a=a+(2,)
                    nw+=1
                    string=''.join(map(str,a))
                    if '2'*(cap+1) in string:continue
                    v=amount(u,a)
                    if v%(1<<h):continue
                    r=v>>h
                    lead=h-len(string.lstrip('2'))
                    expected[r]=min(expected[r],lead)
                actual=table(u,m,cap)[0]
                assert np.array_equal(actual,expected),(u,m,cap)
    print('enumerated constrained words',nw,flush=True)


def allroots(u,cap):
    m,levels=choose_end(u,cap)
    vals={}
    for r in range(1,u+2):
        a=example(u,m,r,cap,levels)
        x,y=split(a)
        X,Y=amount(u,x),amount(u,y)
        assert X+Y==r<<(m-u)
        assert max(X,Y)<u<<(m-u)
        verify(u,X,x)
        verify(u,Y,y)
        vals[r]=(x,y,X,Y)
    print('u',u,'m',m,'gap',m-u,'max run',cap,'roots',u+1,flush=True)
    if u==128:
        r=u
        print('n=128 left', [i for i,b in enumerate(vals[r][0],u+1) if b])
        print('n=128 right',[i for i,b in enumerate(vals[r][1],u+1) if b])
        t=12
        for a in range(1,1<<(t+1)):
            total=a<<(m-t)
            rem=total
            pre=[]
            for i in range(1,u+1):
                w=i<<(m-i)
                take=int(rem>w)
                pre.append(take)
                rem-=take*w
            assert rem%(1<<(m-u))==0
            r=rem>>(m-u)
            x,y,X,Y=vals[r]
            assert X+Y==rem
            verify(0,total-Y,pre+x)
            verify(0,Y,[0]*u+y)
        print('checked all positive full-grid numerators through',a,flush=True)


if __name__=='__main__':
    tiny()
    for u in (128,211,256,512,1024,2048,4096,8192):
        allroots(u,2 if u<512 else 3)
    print('OK')
