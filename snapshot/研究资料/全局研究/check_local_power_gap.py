"""Two local end profiles, the first extra row, and nearest distances to powers."""
from collections import Counter
import ctypes as ct
import numpy as np
from route import here,compile_local
from check_free_positions import W


def down(h):
    marks=np.zeros(h,dtype=np.int64)
    live=list(range(1,h-2))
    for j in range(h-1,2,-1):
        new=[]
        for x in live:
            v=2*x%j
            if v==0 or v==j-1:marks[j]+=1
            elif v==j-2:continue
            else:new.append(v)
        if not new:
            D=j
            break
        live=new
    else:raise AssertionError(h)
    marks[2]=1+marks[4::2].sum()
    assert min(np.flatnonzero(marks[3:])+3)==D
    return D,marks


def test():
    starts=entries=words=odd=aligned=both=0
    for h in range(5,21):
        D,M=down(h)
        C=int(M[2])
        L=D+int(D%2==0)
        if D%2:odd+=1
        N=1<<h
        top=min(N-1,(D-2)*(1<<D)+2)
        w=np.zeros(N,dtype=np.int64)
        for j in range(h):w[1<<j:2<<j]=w[:1<<j]+(j<<j)
        z=np.arange(top+1)
        pred=np.zeros(top+1,dtype=np.int64)
        values=w[:1<<D:2]
        for delta,mass in [(0,C)]+[(1<<(k+int(k%2==0)),M[k]) for k in range(D,h) if M[k]]:
            if delta>top:continue
            pred[delta+values[values<=top-delta]]+=2*mass
        formal=np.bincount(w%N,minlength=N)
        assert np.all(formal[3:top+1]==pred[3:])
        assert formal[0]==formal[2]==C*4
        if 1<<L<=top:
            n=L
            expected=2*(M[L-1]+M[L])+2*C*int((1<<L) in values)
            assert formal[1<<L]==expected
            aligned+=1
            both+=int(M[L-1]*M[L]>0)
        words+=N
        for q in [1,2,3]:
            S=q*N
            result=np.arange(1,S-h+1)
            starts+=len(result)
            for m in range(S-h+1,S+1):
                result=(2*result)%m
                k=S-m
                if k>=3:
                    assert np.count_nonzero(result==k%2)==M[k]
                if k:result=result[result>0]
            cnt=np.bincount(result,minlength=S)
            assert cnt[0]==2*C and cnt[2]==4*C-int(q==1)*(1+h%2)
            low=pred.copy()
            other=pred.copy()
            for j in range(3,h,2):
                if (1<<j)<=top:other[1<<j]-=M[j-1]+M[j]
                if S+2-(1<<j)<=top:low[S+2-(1<<j)]-=M[j-1]+M[j]
            assert np.all(cnt[3:top+1]==low[3:])
            assert np.all(cnt[S+2-z[3:]]==other[3:]),(h,q,D,top)
            entries+=2*(top-2)
    print("all words",words,"ordinary starts",starts,"side entries",entries,
          "odd D",odd,"extra row",aligned,"two sources",both,flush=True)


def check_power(f,l,p=1):
    out=(ct.c_uint64*2)()
    s=f(l,p,out)
    r,one=out
    assert r in {0,s-1,s-2}
    if r==s-1:
        return False,s,r,one
    return True,s,r,one


def power(f):
    tests=0
    for l in range(4,22):
        for p in range(1,l-2):
            ok,s,r,_=check_power(f,l,p)
            y=p<<l
            lo,hi=0,1<<(l-1)
            while hi-lo>1:
                m=(lo+hi)//2
                if W(2*m)<=y:lo=m
                else:hi=m
            if ok:assert W(2*lo)==y
            else:
                assert W(2*lo)==y-(1<<s)+2 and W(2*hi)==y+(1<<s)
            tests+=1
    print("power tests",tests,flush=True)
    for h,D,expected in [(134217728,11821568,[(4036312,0),(10172672,10172670)]),
                          (268435456,99519008,[(45352469,45352468),(86615610,86615608)])]:
        M={}
        for line in (here/f"down_offsets_{h}.tsv").read_text(encoding="ascii").splitlines()[1:]:
            i,z,c=map(int,line.split())
            assert i%2==z
            M[i]=c
        assert min(i for i in M if i>=3)==D and M[2]==1+sum(c for k,c in M.items() if k>=4 and k%2==0)
        top=(D-2).bit_length()+D
        assert [k for k in M if 3<=k<=top]==[D]
        print("h D C M_D",h,D,M[2],M[D])
        for j in range(2):
            ok,s,r,count=check_power(f,D+j)
            assert (s,r)==expected[j]
            low=2*M[2]*int(ok)+2*j*M[D]
            high=low-j*M[D]
            print("exponent",D+j,"exit",s,r,"subtractions",count,"finite",ok,"low high",low,high)


if __name__=="__main__":
    test()
    with compile_local("local_power_gap",("-march=native",)) as lib:
        f=lib.exit_position
        U=ct.c_uint64
        f.argtypes=[U,U,ct.POINTER(U)]
        f.restype=U
        power(f)
