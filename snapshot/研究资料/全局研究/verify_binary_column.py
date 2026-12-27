"""Independent, reverse-order verification at n=160018752.
Uses *full* residue spaces d[i], even for the even moduli, and no C extension
from this project. All matrix entries and matrix products have integer types.
Run with python -B verify_binary_column.py.
"""
from math import gcd,lcm,prod,isqrt
import sys
import numpy as np

L=160018722
N=L+30
p0=L-5
D=[gcd(i,lcm(*range(L,i),*range(i+1,N+1))) for i in range(L,N+1)]
assert all(p0 % j for j in range(2,isqrt(p0)+1))
assert p0>N//2 and gcd(L-1,lcm(*range(p0+1,L-1),*range(L,N+1)))==1
assert D==[5814,29,4,75,14,11,552,13,10,9,4,7,6,5,16,3,22,17,1260,
           19,26,3,8,5,6,7,4,99,50,23,1392]
assert lcm(*D)==776363187600
assert [gcd(lcm(*D),x) for x in range(L,N+1)]==D
assert prod(x//d for x,d in enumerate(D,L))*lcm(*D)==lcm(*range(L,N+1))
P,ROOT=map(int,sys.argv[1:]) if len(sys.argv)>1 else (59,4)
assert 2<=P<=251 and 1<ROOT<P and pow(ROOT,29,P)==1
assert all(P%j for j in range(2,isqrt(P)+1))
T=np.int32
# Each ordinary matrix product has at most 5814 terms < 251^2.
assert 5814*251**2 < 1<<31
Z=np.array([pow(ROOT,i,P) for i in range(29)],dtype=T)


def intervals(i,e=None):
    # Output coordinate in the next residue space (or mod e).
    a=D[i]
    if e is None: e=D[i+1]
    assert gcd(a,e)==1
    x=np.arange(a,dtype=np.int64)[:,None]
    y=np.arange(e,dtype=np.int64)
    first=x+a*((y-x)*pow(a,-1,e)%e)
    return (((L+i-1-first)//(a*e)+1)%P).astype(T)


def transition(i,c):
    indices=(2*np.arange(D[i])+np.asarray(c)[...,None])%D[i]
    return M[i][indices]


def blocks(lo,hi,limit=650000):
    # Natural row direction: columns index the state *after* the block.
    period=lcm(*D[lo:hi+1])
    out=np.empty((period,D[lo],D[hi+1]),dtype=T)
    chunk=max(12,limit//max(D[j]*D[j+1] for j in range(lo,hi+1)))
    for a in range(0,period,chunk):
        c=np.arange(a,min(a+chunk,period))
        p=transition(lo,c)
        for j in range(lo+1,hi+1):
            p=(p@transition(j,c))%P
        out[c]=p
    return out


def start_weight():
    # Count (input, z0) by c mod 5814. Count every preimage of doubling.
    j=np.arange(D[0]//2,dtype=np.int64)
    counts=((L-2-j)//(D[0]//2)+1)%P
    by_residue=M[0]@Z[(-2*np.arange(29))%29]%P
    w=np.empty(D[0],dtype=T)
    for k in range(0,D[0],64):
        c=np.arange(k,min(k+64,D[0]))
        w[c]=by_residue[(2*j+c[:,None])%D[0]]@counts%P
    return w


def centers():
    # Integrate the 17 and 19 components on the two sides of T18.
    w=start_weight()
    p17=transition(17,np.arange(17))
    p19=transition(19,np.arange(19))
    # Tensor S[u,b,x,y] = sum over v mod 17 of W(u,v,b) T17(v)[x,y].
    grid=np.arange(D[0])
    weights=np.empty((18,19,17),dtype=T)
    weights[grid%18,grid%19,grid%17]=w
    S=(weights.reshape(-1,17) @ p17.reshape(17,-1)%P).reshape(18,19,17,D[18])
    H=np.empty((1260,17,26),dtype=T)
    # T18 maps 1260 rows to 19 columns. S*T18*T19 is summed over b mod 19.
    # This version retains the direct weighted product in bounded batches.
    for a in range(0,1260,6):
        c=np.arange(a,a+6)
        mid=(S[c%18].reshape(6,19*17,1260) @ transition(18,c))%P
        H[c]=((mid.reshape(6,19,17,19) @ p19)%P).sum(axis=1,dtype=T)%P
    return H

def outside():
    # Left weights on all residues mod 13, first summing the two short blocks.
    base=np.array([sum(int(Z[x%29]) for x in range(a,(L+1)%(4*29),4))%P
                   for a in range(4)],dtype=T)
    # The complete 4*29-periods sum to 0.
    a=base@blocks(2,4)%P
    b=blocks(5,6)
    left=np.empty((lcm(len(a),len(b)),13),dtype=T)
    for k in range(0,len(left),4096):
        c=np.arange(k,min(k+4096,len(left)))
        left[c]=(a[c%len(a),None,:]@b[c%len(b)])[:,0,:]%P
    del a,b
    # Right weights on all residues mod 3. Collapse 27..29 first.
    end=intervals(29,29)@Z[(2*np.arange(29))%29]%P
    y=end[(2*np.arange(23)+np.arange(23)[:,None])%23]
    a=blocks(21,26)
    b=blocks(27,28)
    p=lcm(23,len(b))
    r=np.empty((p,99),dtype=T)
    for k in range(0,p,512):
        c=np.arange(k,min(k+512,p))
        r[c]=(b[c%len(b)]@y[c%23,:,None])[:,:,0]%P
    right=np.empty((lcm(p,len(a)),3),dtype=T)
    for k in range(0,len(right),2048):
        c=np.arange(k,min(k+2048,len(right)))
        right[c]=(a[c%len(a)]@r[c%p,:,None])[:,:,0]%P
    return left,right


def join():
    print('shared modulus',lcm(*D),'mod',P,'root',ROOT,flush=True)
    central=centers()
    print('center',central.shape,int(central.sum())%P,flush=True)
    left,right=outside()
    print('outside',left.shape,right.shape,int(left.sum())%P,int(right.sum())%P,flush=True)
    middle=blocks(8,16)
    # Sum the 13 component by its joint action at 7 and 20.
    W=np.empty((2,39,260),dtype=T)
    for parity in (0,1):
        c=np.arange(parity,26,2)
        W[parity]=(np.einsum('cij,ckl->iljk',transition(7,c),transition(20,c),
                             dtype=T)%P).reshape(39,260)
    total=0
    s=277200
    assert lcm(len(left),len(right),len(middle))==s*23
    assert all(s%x==0 for x in (len(central),len(middle),2))
    for k in range(0,s,480):
        c=np.arange(k,min(k+480,s))
        # First integrate c mod 23 against the two outside weights.
        q=c[None,:]+s*np.arange(23)[:,None]
        ends=(np.einsum('aci,acj->cij',left[q%len(left)],right[q%len(right)],
                        dtype=T)%P).reshape(len(c),39)
        center=(middle[c%len(middle)]@central[c%len(central)]%P).reshape(len(c),260)
        for r in (0,1):
            y=ends[r::2]@W[r]%P
            total+=int((y*center[r::2]).sum())
    print('unscaled',total%P,'character',total*(N//D[-1])%P,flush=True)
    assert total*(N//D[-1])%P!=0


if __name__=='__main__':
    M=[intervals(i) for i in range(29)]
    join()
