"""Verify exact worst delays. A single input word is chosen for each pair separately."""
import ctypes as ct
import sys
import numpy as np
from route import compile_local


def bfs(t, first, target, step):
    layer = {first}
    i = t
    while not any(target(x) for x in layer):
        i += 1
        assert i-t < 255
        layer = {y for x in layer for y in step(x, i)}
    return i-t


def signed(t, x):
    return bfs(t, x, lambda d:d==0,
               lambda d,i:(2*d-s*i for s in (-1, 0, 1) if abs(2*d-s*i)<i))


def common(t, x, y):
    if t >= 64:
        a = np.asarray([x*t+y],dtype=np.int64)
        for n in range(t+1,t+255):
            u, v = np.divmod(a, n-1)
            a = np.unique(np.concatenate([((2*u+e)%n)*n + (2*v+e)%n for e in (0,1)]))
            if np.any(a%(n+1) == 0):
                return n-t
        raise AssertionError(t)
    return bfs(t, (x,y), lambda p:p[0]==p[1],
               lambda p,i:(((2*p[0]+e)%i,(2*p[1]+e)%i) for e in (0, 1)))


def verify(table, pair):
    for t in range(2, 28):
        if pair:
            best = max(common(t,x,y) for y in range(t) for x in range(y))
        else:
            best = max(signed(t,x) for x in range(1,t))
        assert best == table[t, 0]
    print("all starts up to 27 checked by independent forward search", flush=True)
    limit = len(table)-1
    print("t range, maximal shortest steps, witness layer and state(s)", flush=True)
    for h in range(1, limit.bit_length()):
        lo, hi = 1<<h, min(2<<h, limit+1)
        t = lo+int(table[lo:hi, 0].argmax())
        d, *w = table[t].tolist()
        assert (common if pair else signed)(t, *w) == d
        print((lo, hi-1), d, t, w, flush=True)


def measure(fn, limit, pair):
    end = limit+180
    size = end*end if pair else end
    p = np.empty(size, np.uint8)
    q = np.empty_like(p)
    out = np.zeros((limit+1, 2+int(pair)), np.int32)
    fn.argtypes = [ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p]
    fn.restype = ct.c_int
    err = fn(end, limit, p.ctypes.data, q.ctypes.data, out.ctypes.data)
    assert err == 0, err
    print("common" if pair else "strict signed", flush=True)
    verify(out,pair)
    return out


if __name__ == "__main__":
    a, b = (2047, 65535) if len(sys.argv)==1 else map(int,sys.argv[1:3])
    with compile_local("meeting_delay",("-march=native",)) as lib:
        R = measure(lib.signed_table, b, False)
        P = measure(lib.pair_table, a, True)
    assert (R[:a+1,0] <= P[:,0]).all()
