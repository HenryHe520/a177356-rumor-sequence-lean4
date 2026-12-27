"""All residues, exact dyadic values. L_h=K_h(0), V_h=L_h-L_(h-1)."""
from route import compile_local
from check_center_average import kernel
import numpy as np
import ctypes as ct
import sys


def peak(t):
    i=int(np.argmax(t))
    return f'{t[i]:.9g}@{i}'


def study(h):
    assert h%2 and 3<=h<=21
    out=np.zeros(1<<h,dtype=np.uint64)
    with compile_local('phase_extrema',('-march=native',)) as lib:
        lib.all_g.argtypes=[ct.c_uint,np.ctypeslib.ndpointer(dtype=np.uint64,flags='C_CONTIGUOUS')]
        lib.all_g.restype=None
        lib.all_g(h,out)
    print('h Lmax@s Gmax@s Vmax@s max_abs_dG@s rms_dG Lrms_centered Vmin Gzero_frac')
    L=np.array([1.0])
    g=np.array([0.0])
    for j in range(1,h+1):
        Q=1<<j
        g_old=np.tile(g,2)
        if j==1:g=np.array([1.,0.])
        elif not j%2:g=g_old
        else:
            g=np.zeros(Q)
            g[::2]=out[Q//2:Q]/(Q//8)
        d=g-g_old
        assert g.sum()==Q/2
        prev=np.tile(L,2)
        L=np.roll(prev,1)+g
        assert L.sum()==Q*(1+j/2.)
        if j<=7:
            for s in range(Q):
                assert L[s]*Q==kernel(j,s)[0]
        V=L-prev
        assert V.min()>=0.
        print(j,peak(L),peak(g),peak(V),peak(np.abs(d)),*(f'{v:.9g}' for v in (
            np.mean(d*d)**.5,L.std(),V.min(),np.mean(g==0))),flush=True)
    for name,t in [('L',L),('V',V),('G',g),('abs_dG',np.abs(d))]:
        p=np.argsort(t)[-10:][::-1]
        print(name,'largest 10 (s, value)',[(int(i),float(t[i])) for i in p])
    return out


if __name__=='__main__':
    study(int(sys.argv[1]) if len(sys.argv)>1 else 17)
