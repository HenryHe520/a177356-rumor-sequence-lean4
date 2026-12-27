"""Checks of the algebra and filtration for shifted layer/position windows.
No experiment here assumes or constructs a permanent integer trajectory.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
import numpy as np

stats=Counter()
errors=Counter()


def close(name,a,b,tol=1.e-8):
    err=np.max(np.abs(a-b),initial=0.)
    assert err<tol,(name, err)
    errors[name]=max(errors[name],float(err))


def valuation(x):
    a=abs(x)
    if not a:
        return 100
    return (a&-a).bit_length()-1


def check_repeat():
    for length in range(1,8):
        for bits in product([0,1],repeat=length):
            C=[0]
            E=[0]
            for i,bit in enumerate(bits,1):
                C.append(2*C[-1]+bit)
                E.append(2*E[-1]+bit*i)
            u=283
            z=127
            for j in range(1,length+1):
                z=2*z-(u+j)*bits[j-1]
                assert z==(127<<j)-u*C[j]-E[j]
                stats['iterated_recursion']+=1
            for a,c in [(-1,2),(1,1),(0,1),(-1,1),(-1,3),(-3,7),(4,-6)]:
                freq=[Fraction(a-c*v,1<<j) for j,v in enumerate(C)]
                for e in range(1,len(C)):
                    for d in range(e):
                        k=e-d
                        sub=C[e]-(C[d]<<k)
                        assert (freq[e]==freq[d])==(c*sub==-a*((1<<k)-1))
                        stats['direction_equalities']+=1
                scale=min(valuation(a),valuation(c))
                A,B=a>>scale,c>>scale
                for K in range(1,min(length,5)+1):
                    v=[]
                    for j in range(K,len(C)):
                        if B%2 and (A-B*C[j])%(1<<K)==0:
                            continue
                        x=a-c*C[j]
                        assert x!=0
                        v.append(valuation(x)-j)
                    assert max(Counter(v).values(),default=0)<=(K if B%2 else 1)
                    stats['valuation_classes']+=1


def energy():
    rng=Random(41104)
    n=11
    u=np.arange(1<<n,dtype=np.int64)
    tone=np.exp(2j*np.pi*u/(1<<n))
    for _ in range(300):
        D=rng.randrange(2,7)
        a,c=rng.choice([(-1,2),(-1,3),(-2,5),(0,1),(3,-5),(4,8)])
        C=[0]
        for i in range(D-1):
            C.append(2*C[-1]+rng.randrange(2))
        val={valuation(a-c*x)-d:(a-c*x,d) for d,x in enumerate(C) if a-c*x}
        order=sorted(val.items(),reverse=True)
        if not order:
            continue
        J=list(range(1+max(0,order[0][0]),n-D+1))
        if not J:
            continue
        running=np.zeros((len(u),len(J)),dtype=np.complex128)
        Q=np.zeros_like(u,dtype=float)
        fs=np.zeros((n,len(u)),dtype=np.complex128)
        old=np.zeros(len(u))
        for k,(v,(num,d)) in enumerate(order,1):
            unit=1j**rng.randrange(4)
            terms=np.array([unit*tone[((u*num)<<(n-d-j))%(1<<n)] for j in J]).T
            for l,j in enumerate(J):
                fs[j-v-1]+=terms[:,l]*np.conj(running[:,l])
            old+=Q
            running+=terms
            Q=(np.abs(running)**2).sum(1)
            close('energy_expansion',Q,k*len(J)+2*np.real(fs.sum(0)))
            assert np.all((np.abs(fs)**2).sum(0)<=k*old+1.e-8)
            for l,row in enumerate(fs):
                close('martingale_sign',row,-np.roll(row,1<<l))
            stats['partial_energies']+=len(u)
            stats['sign_flips']+=n*len(u)


if __name__=='__main__':
    check_repeat()
    energy()
    for name,val in sorted(stats.items()):
        print(name,val)
    for name,val in sorted(errors.items()):
        print('max_float_error',name,'%.3g'%val)
    print('all checks passed')
