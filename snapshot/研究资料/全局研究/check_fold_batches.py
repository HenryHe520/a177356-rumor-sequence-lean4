"""Whole-layer folded images from an exact initial congruence mask.
Run in this directory. No disk databases or random sampling of the large layer.
"""
from route import compile_local
from time import monotonic
import ctypes as ct
import argparse

U = ct.c_uint64
V = ct.c_void_p


def config(lib):
    for name, types in [
        ('initial', [U,U,V,V]), ('dense',[U,U,U,V,V,V]),
        ('unpack',[U,V,V,U]), ('sparse',[U,U,V,U,V,V,ct.c_uint]),
        ('replay',[U,U,U]), ('first_zero',[U,U,U])
    ]:
        f = getattr(lib, name)
        f.argtypes, f.restype = types, (None if name == 'initial' else U)


def start(lib, t, h):
    assert 4 <= t <= 1 << 34 and not t%2 and 8 <= h <= 30 and not h%2
    a = (U * (1 << (h-7)))()
    lib.initial(t+h,h,a,type(a)())
    return a


def dense(lib, n, jump, a):
    assert 0 <= jump <= 1 << 34
    to = (U * (1+(n+jump+1)//128))()
    used = U()
    size = lib.dense(n,jump,len(a),a,to,ct.byref(used))
    assert 1 <= size <= used.value <= (n+1)//2
    return to, size, used.value


def unpack(lib, a, size):
    b = (U * size)()
    assert lib.unpack(len(a),a,b,size) == size
    return b


def sparse(lib, n, jump, a, size):
    assert 0 < size <= len(a)
    bits = (2*size-1).bit_length()
    to = (U * size)()
    table = (U * (1 << bits))()
    c = lib.sparse(n,jump,a,size,to,table,bits)
    assert 1 <= c <= size
    return to,c


def short_step(m,S):
    return {min(2*x,m+2-2*x) for x in S}


def check(lib):
    cases = 0
    for t in range(4,806,2):
        S = set(range(1,(t+2)//2+1))
        for h in range(1,19):
            S = short_step(t+h,S)
            if h < 8 or h%2:
                continue
            a = start(lib,t,h)
            n = (t+h)//2
            u,sz,r = dense(lib,n,0,a)
            b = unpack(lib,u,sz)
            assert r == sz and {2*y for y in b} == S
            jump = (t+5*h)%29
            v,vsz,used = dense(lib,n,jump,a)
            d,dsz = sparse(lib,n,jump,b,len(b))
            X = S.copy()
            for i in range(1,2*jump+1):
                X = short_step(t+h+i,X)
            assert used == sz and vsz == dsz
            assert {2*y for y in unpack(lib,v,vsz)} == {2*y for y in d[:dsz]} == X
            cases += 1
    print('whole-layer comparisons',cases,flush=True)


def resolve(lib,n,jump,a,c):
    # The right endpoint is known to have one distinct value.
    while jump > 1:
        mid = jump//2
        b,d = sparse(lib,n,mid,a,c)
        if d == 1:
            jump = mid
        else:
            a,c,n,jump = b,d,n+mid,jump-mid
    b,d = sparse(lib,n,1,a,c)
    assert d == 1 and c == 2
    p,q = (lib.replay(2*n,2*y,2*n+1) for y in a[:c])
    assert p != q and p+q == n+2 and 2*b[0] == 2*min(p,q)
    return 2*n+2, 2*b[0], a[:c], (p,q)


def run(lib,t,cap,h,cut):
    assert t+h+2 < cap <= 1 << 44 and cap%2 == 0
    print('layer', t, 'cap', cap, 'initial bits',h,'threshold',cut,flush=True)
    origin = monotonic()
    a = start(lib,t,h)
    n = (t+h)//2
    work = 0
    c = None
    print('type layer size input_size cumulative_two_steps seconds',flush=True)
    while True:
        # First few dense batches, then convert to a list.
        jump = min(cap//2-n, max(4,(2*n-t)//4))
        new,d,r = dense(lib,n,jump,a)
        assert c is None or r == c
        work += r*jump
        print('bitset',2*(n+jump),d,r,work,round(monotonic()-origin,2),flush=True)
        if d == 1:
            f,size,_ = dense(lib,n,0,a)
            assert size > 1
            result = resolve(lib,n,jump,unpack(lib,f,size),size)
            break
        n += jump
        c = d
        a = new
        del new
        if 2*n == cap:
            return None
        if c <= cut:
            a = unpack(lib,a,c)
            while 2*n < cap:
                jump = min(cap//2-n,max(1,(2*n-t)//5))
                b,d = sparse(lib,n,jump,a,c)
                work += c*jump
                print('list',2*(n+jump),d,c,work,round(monotonic()-origin,2),flush=True)
                if d == 1:
                    result = resolve(lib,n,jump,a,c)
                    break
                a,c,n = b,d,n+jump
            else:
                return None
            break
    m,y,pre,pair = result
    print('first unique layer after initial mask',m,'value',y,
          'preceding half-coordinates',pre,'odd predecessors',pair,flush=True)
    assert lib.replay(0,1,m) == y
    print('folded reference verified',m,y,'seconds',round(monotonic()-origin,2),flush=True)
    return m,y


def exact_zero(lib,t,result,limit,witness):
    m,d = result
    assert m <= limit <= 1 << 55
    a = lib.first_zero(m,d,limit)
    b = lib.first_zero(m,m+2-d,limit)
    print('first true zeros from two orientations',a,b,flush=True)
    if not a or not b:
        print('zero horizon not resolved',flush=True)
        return None
    upper = max(a,b)
    print('all starts through', t,'die by',upper,flush=True)
    for x in range(1,min(t,witness)+1):
        z = lib.first_zero(t,x,upper)
        assert z != 0
        print('example', t,x,z,flush=True)
        if z == upper:
            print('sharp upper limit verified at',t,x,flush=True)
            break
    return upper


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--check',action='store_true')
    p.add_argument('--t',type=int,default=0)
    p.add_argument('--cap',type=int,default=50_000_000_000)
    p.add_argument('--h',type=int,default=26)
    p.add_argument('--cut',type=int,default=2_000_000)
    p.add_argument('--zero',type=int,default=0)
    p.add_argument('--witness',type=int,default=2)
    args = p.parse_args()
    with compile_local('fold_batches',('-march=native',)) as lib:
        config(lib)
        if args.check:
            check(lib)
        if args.t:
            result = run(lib,args.t,args.cap,args.h,args.cut)
            if result and args.zero:
                exact_zero(lib,args.t,result,args.zero,args.witness)
