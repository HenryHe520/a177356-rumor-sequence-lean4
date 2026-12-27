"""Compare finite cutoff tables with two-variable coefficient extraction."""
import numpy as np


def verify(M,choice):
    if choice=='zero':
        a=np.ones(M,dtype=np.int16)
        a[0]=0
    else:
        a=(np.arange(M,dtype=np.int32)**2%17).astype(np.int16)
    B=np.zeros((M+3,M+3),dtype=np.int16)
    for n in range(M,1,-1):
        r=np.arange(1,n)
        B[r-1,n+1-r]=a[r]
        a=a[(2*np.arange(n-1))%n]
    c=np.zeros_like(B)
    for i in range(M+1):
        for j in range(M+1-i):
            if 2*i+j<=M:c[i,i+j]+=B[2*i+1,j]
            if i+2*j<=M:c[i+j,j]+=B[i,2*j+1]
        if i+1<=M:c[i+1,1]-=B[i,3]
    grid=np.indices(B.shape).sum(axis=0)<M
    assert np.array_equal(c[grid],B[grid])
    return int(grid.sum()),int(np.count_nonzero(B[:M-2,3]))


if __name__=='__main__':
    for choice in ('zero','polynomial'):
        log=[verify(M,choice) for M in [20,53,64,135,502,719,1001]]
        print(choice,"coefficients compared, nonzero boundary corrections",*map(sum,zip(*log)))
