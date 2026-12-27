"""Weights for the sum of overlapping 16-step fibre counts."""
import pathlib
from check_overlap_unreduced import compile_local,check
if __name__=="__main__":
    with compile_local("overlap_unreduced",("-march=native",)) as lib:
        for a,b in [(2,5),(2,1),(5,2),(1,3)]:
            if pathlib.Path("pause_replay.flag").exists():break
            check(lib,16,a,b,0,65536)
