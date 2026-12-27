"""Recheck the full tables using forward recursion and bitwise complements."""
import csv
from pathlib import Path
from ctypes import c_uint as U, c_ushort as S
from route import compile_local

def check(lib,h,runs):
    n=1 << h
    name=f"phase_{h}_{runs}.tsv"
    with open(name,encoding="ascii") as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    assert [int(row["d"]) for row in rows]==list(range(1,n))
    tab=(S*(n*n//2))()
    A=U*n
    mins=A()
    lib.new_min(h,tab,A(),A(),mins)
    opt=[]
    x,y,z=A(),A(),A()
    for row in rows:
        if Path("pause_replay.flag").exists():
            print("paused")
            return False
        d=int(row["d"])
        lib.path_min(h,d,n*runs,tab,x,y,z)
        assert z[0]==int(row["minimum"]),(d,z[0],row)
        if d%512:
            opt.append((z[0],d))
    print(name,"checked",len(rows),"min total",sum(mins),"except 512",min(opt),flush=True)
    return True
if __name__=="__main__":
    import sys
    with compile_local("paired_min_check",("-march=native",)) as lib:
        for h in map(int,sys.argv[1:]):
            if not check(lib,h,2 if h==9 else 1):
                break
