"""Compare all actual starts and the predicted word support, with no orbit pruning."""
import numpy as np
def w(v):
    return sum(i<<i for i in range(v.bit_length()) if v>>i&1)
def check(n,B,L):
    M=1<<n
    S=M-B*n-n//2
    T=M+B*n+L
    mask=(1<<L)-1
    total=1<<((2*B+1)*L)
    counts=np.zeros((L+1,total),dtype=np.int64)
    for a in range(1,S+1,1<<18):
        z=np.arange(a,min(a+(1<<18),S+1),dtype=np.int32)
        alive=z>2
        bits=np.zeros_like(z)
        words=[]
        for m in range(S+1,T+1):
            z+=z
            digit=z>=m
            z-=np.where(digit,m,0).astype(np.int32)
            alive&=z>2
            bits=((bits<<1)+digit)&((1<<(2*L))-1)
            if m>=M-B*n+L and (m-M-L)%n==0:
                words.append(bits)
            if m==M+B*n:
                alive_right=[alive.copy()]
            if m>M+B*n:
                alive_right.append(alive.copy())
        assert len(words)==2*B+1
        for left in range(L+1):
            code=np.zeros_like(z)
            for u in words:
                code=(code<<L)|((u>>left)&mask)
            counts[left]+=np.bincount(code[alive_right[L-left]],minlength=total)
    ar=np.arange(total,dtype=np.int64)
    x=(ar>>(B*L))&mask
    y=(ar>>((B-1)*L))&mask
    W=np.array([w(j) for j in range(mask+1)])
    rec=[]
    for left in range(L+1):
        r=L-left
        ok=((W[x]-r*x-y-1)&mask)<r+2
        c=counts[left]
        assert not c[~ok].any()
        N=(1<<(2*B*L))*min(1<<L,r+2)
        assert ok.sum()==N
        q=c[ok]
        rec.append((int((q==0).sum()),N,int(q.min()),int(q.max())))
    print(n,B,L,'missing/allowed min..max in left=0,...,L order:',*(f'{m}/{N} {l}..{u}' for m,N,l,u in rec),flush=True)
    return all(x[0]==0 for x in rec)
if __name__=='__main__':
    for B,L,ns in [(1,3,[12,15,17,19]),(1,4,[16,18,20,21]),(2,2,[12,16,20]),(2,3,[16,19,21,22])]:
        for n in ns:
            ok=check(n,B,L)
