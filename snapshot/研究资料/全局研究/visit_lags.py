"""Split the variance by lag and phase. Sampling only, no appeal to a limit."""
from visit_moments import compile_local,ct,U,direct
import numpy as np
def trial(lib,width,n,offset,size):
    def integer(v):
        return (U*(width//64)).from_buffer_copy(v.to_bytes(width//8,'little'))
    S=(1<<n)+offset
    h=5*n
    assert h<=4096 and S.bit_length()+2<width
    a=(U*(3*h))()
    full=not size
    if full:size=S
    lib.visit_lags(integer(S),integer((1<<S.bit_length())-1),integer(S//n),h,size,int(not full),2026122401+S%503,a)
    ct_,products,pairs=np.ctypeslib.as_array(a).reshape(3,h)
    assert int(products.sum())==int(ct_.sum())+2*int(pairs.sum())
    if full and n<14:assert int(products.sum())==direct(n,S,h)[-1]
    p=ct_/size
    v=p.sum()
    bypos=products/size-v*p
    byphase=bypos.reshape(5,n).sum(0)
    bylag=2*(pairs/size-np.correlate(p,p,'full')[h-1:])
    bylag[0]=v-np.sum(p*p)
    assert abs(bylag.sum()-byphase.sum())<1e-9
    w=(n-1).bit_length()
    if 4*w>=n:
        print('checked full count and both variance identities',n,offset)
        return
    g=np.arange(h)
    delta=(g+n//2)%n-n//2
    near=(delta>=-2*w)&(delta<=2*w)
    g0=g<=2*w
    print('n',n,'a',offset,'size',size,'mean %.6f var %.6f'%(v,bylag.sum()))
    print('var by lags: exact diagonal, 1..2w, plus/minus 2w around positive multiples, other')
    print(' '.join('%.6f'%x for x in (bylag[0],bylag[1:2*w+1].sum(),bylag[near&~g0].sum(),bylag[~near].sum())))
    print('by lag group k*n+-2w',' '.join('%.6f'%bylag[abs(g-k*n)<=2*w].sum() for k in range(1,6)))
    print('by phase, sum over all rows: last 2w, first 2w, rest',' '.join('%.6f'%x for x in (byphase[-2*w:].sum(),byphase[:2*w].sum(),byphase[2*w:-2*w].sum())))
    print('near n:',' '.join('%d=%.4f'%(k,bylag[n+k]) for k in range(-w,w+1)))
    print('last w phase entries:',' '.join('%.5f'%x for x in byphase[-w:]),flush=True)
if __name__=='__main__':
    for width,ns in ((64,[(12,0),(60,1000000)]),(128,[(120,1000000)]),(256,[(240,400000)])):
        with compile_local('visit_lags',('-DWIDTH='+str(width),)) as lib:
            ptr=ct.POINTER(U)
            lib.visit_lags.argtypes=[ptr,ptr,ptr,ct.c_uint,U,ct.c_int,U,ptr]
            lib.visit_lags.restype=None
            for n,sz in ns:
                for off in (-n,n):trial(lib,width,n,off,sz)
