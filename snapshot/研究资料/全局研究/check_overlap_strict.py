from route import compile_local
import ctypes as c
import pathlib
from check_overlap_subshift import permit
U,Q=c.c_uint,c.c_uint64

def upper(k,num,den):
    e=48*den-k*num
    if e<=0:return 1
    l,r=0,2**48
    while r>l+1:
        m=(l+r)//2
        if m**den<1<<e:l=m
        else:r=m
    assert r**den>=1<<e>(r-1)**den
    return r

def check(lib,h,num,den,kind,ref,binary=False):
    n=2**h
    z=(Q*3)()
    if kind==2:
        # Generate all permitted second words by forward enumeration.
        graph=[(0,0,0),(0,1,1),(1,2,0),(2,2,1),(2,3,0),(3,0,1)]
        S={(s,0) for s in range(4)}
        for i in range(h):
            S={(t,2*a+b) for s,a in S for r,t,b in graph if s==r}
        words={a for _,a in S}
        legal=[int(a in words) for a in range(n)]
    elif kind==1:
        legal=[int(format(a,'03b')[-3:] not in ('010','101')) for a in range(n)]
    else:legal=[1]*n
    assert all(permit(a,h,kind)==legal[a] for a in range(n))
    weight=(Q*(n+1))(*(upper(int(k!=0) if binary else k,num,den) for k in range(n+1)))
    lib.cross(h,(U*n)(),(U*n)(),(Q*(n//2))(),(Q*(n//2))(),(U*n)(*legal),weight,z)
    s,r,m=z
    lr=r+h-1-45+(m-1).bit_length()
    print("h,beta,lang",h,num,den,kind,"binary",binary,"sum min,shift,max",s,r,m,"logZ upper",lr,flush=True)
    assert s=={15:99088,16:198272}[h] and lr<=ref
if __name__=="__main__":
    with compile_local("overlap_unreduced",("-march=native",)) as lib:
        for param in [(15,10,1,0,20000,True),(15,8,1,0,20000,True),(15,7,1,0,20000,True)]:
            if pathlib.Path("pause_replay.flag").exists():break
            check(lib,*param)
