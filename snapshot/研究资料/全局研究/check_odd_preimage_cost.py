from route import compile_local,here
import ctypes as ct
import argparse
from time import monotonic
I=ct.c_uint32

def slow(h,rounds):
    M=1<<h;R=2*M
    inf=100000000
    prev=[0]*M
    result=[]
    for e0 in range(2,R*rounds+1,2):
        e=e0+8*R
        score=[inf]*M
        for i,a in enumerate(prev):
            for b,c in ((0,0),(0,1),(1,0),(1,1)):
                y=((8*i-2*b*(e-1)-c*e)%R)//2
                score[y]=min(score[y],a)
        # check each lifted even residue at both exceptional sides and once in the interior
        for y in range(M):
            if score[y]>=inf:continue
            pts={R+2*y}
            for j in range(1,h):
                for z in (1<<j,e+2-(1<<j)):
                    if z%R==2*y:pts.add(z)
            for z in pts:
                row={z}
                for s in range(e,e-h,-1):
                    row={(r+b*s)//2 for r in row for b in (0,1) if (r+b*s)%2==0 and r not in (1,s+1)}
                if row and not any(r%2 for r in row):break
            else:
                score[y]+=1
        prev=score
        if not e0%R:result.append(min(prev))
    return result

def run(f,h,rounds):
    M=1<<h
    aa=(I*M)();bb=(I*M)();ww=(I*M)();ok=(ct.c_uint8*M)()
    result=(I*rounds)()
    tic=monotonic()
    n=f(h,rounds,aa,bb,ww,ok,result)
    assert result[-1]==n
    if h<=8:
        ref=slow(h,rounds)
        assert list(result)==ref,(h,ref,list(result))
    print(h,M,list(result),n/(rounds*M),.5+.5*n/(rounds*M),round(monotonic()-tic,2),flush=True)
    return n

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--max-h',type=int,default=16)
    a=p.parse_args()
    with compile_local("odd_preimage_cost",("-march=native",)) as lib:
        f=lib.min_good
        f.argtypes=[I,I,ct.POINTER(I),ct.POINTER(I),ct.POINTER(I),ct.POINTER(ct.c_uint8),ct.POINTER(I)]
        f.restype=I
        for h in range(2,a.max_h+1,2):
            if (here/'pause_replay.flag').exists():break
            run(f,h,2 if h<=12 else 1)
