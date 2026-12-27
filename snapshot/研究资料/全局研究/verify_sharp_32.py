"""One physical step at a time, no folding, congruence shortcut, or reset."""
from route import compile_local, U, here
import ctypes as ct


def verify(lib):
    lib.full_step.argtypes=[U,U,U,ct.POINTER(U)]
    lib.full_step.restype=U
    m,r = (1<<32)-2,1
    end = 353_617_531_486
    first=m
    checkpoints = {
        4_294_967_296:4, 13_335_100_096:3_071_727_938,
        39_554_086_678:2, 129_465_909_328:2, 212_089_391_808:2, end:0
    }
    last = m
    print('start',m,r,flush=True)
    while m < end:
        if (here/'pause_replay.flag').exists():
            print('paused at',m,r,flush=True)
            return
        info=(U*2)()
        stop=min(m+(1<<30),min(j for j in checkpoints if j>m))
        k=lib.full_step(m,r,stop,info)
        prev,y=info
        assert m < k <= stop
        assert 0 < prev < k-1 and y==2*prev%k
        assert (y==0)==(k==end)
        if k in checkpoints:
            assert y==checkpoints[k]
        if y<=2 or k in checkpoints or k-last>=1<<34:
            print('layer',k,'previous',prev,'value',y,flush=True)
            last=k
        m,r=k,y
    print('first zero',end,'elapsed layers',end-first,flush=True)


if __name__ == '__main__':
    with compile_local('route_verify') as lib:
        verify(lib)
