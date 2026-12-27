"""Independent pointwise check of all 2^21 inputs, using original weights."""
from route import compile_local
import ctypes as ct

with compile_local('weighted_grid_check',('-march=native',)) as lib:
    lib.verify_grid.argtypes=[ct.c_int,ct.POINTER(ct.c_int)]
    lib.verify_grid.restype=None
    for shift in [1,0]:
        hist=(ct.c_int*394)()
        lib.verify_grid(shift,hist)
        assert sum(hist)==1<<21 and not hist[393]
        last=max(i for i,c in enumerate(hist) if c)
        print('Step 2^-20, translation',('2^-257' if shift else '0'),flush=True)
        print('points',sum(hist),'last',last,'finished by 278',sum(hist[:279]),'remaining',sum(hist[279:]),flush=True)
        if shift:
            assert last<=278
            print('all terminal positions',[(i,c) for i,c in enumerate(hist) if c],flush=True)
        else:
            print('exactly at 258 and 278',hist[258],hist[278],flush=True)
            print('after 278',[(i,c) for i,c in enumerate(hist) if i>278 and c],flush=True)
