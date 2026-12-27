from route import compile_local
import numpy as np
import ctypes as ct
from math import log2
from scipy.optimize import minimize_scalar

def run(lib,D,h=100):
    f=lib.box_scan
    f.argtypes=[ct.c_int32]*2+[ct.c_void_p]*2+[ct.c_int32,ct.c_void_p,ct.c_int32]
    f.restype=ct.c_int32
    work=np.empty(5*D*D+4*D)
    table=np.empty(h)
    def scan(u,weights,width=1):
        weights=np.ascontiguousarray(weights,dtype=np.float64)
        assert weights.shape==(D,)
        ret=f(D,u,work.ctypes.data,table.ctypes.data,h,weights.ctypes.data,width)
        assert not ret
        return np.log2(table)/np.arange(1,h+1), work[:D*D].reshape(D,D)
    return scan

def freq(l,h=.6):
    def target(c):
        a=np.zeros((l-1,l-1))
        a[:,0]=1
        for i in range(1,l-1):a[i-1,i]=1
        a[-1,-1]+=2**c
        return (log2(max(abs(np.linalg.eigvals(a))))-h)/c
    opt=minimize_scalar(target,bounds=(.001,2),method='bounded')
    return opt.fun,opt.x

def tests(lib,D=512,h=80):
    for l in range(2,11):
        print('freq',l,*map(lambda x:round(x,5),freq(l)))
    for q,p in [(3,4),(1,3),(1,4),(1,1)]:
        b=q+p
        u=D*q//b
        if 2*q==b:u-=1
        d=abs((b*(np.arange(D)+.5)+D/2)%D-D/2)+b/2+max(abs(q*D-u*b),abs(q*D-(u+1)*b))
        scan=run(lib,D,h)
        print('t',q,b,'D',D)
        for l in [4,6,7,8] if b<4 else [3,4,5,6]:
            f=freq(l)[0]
            w=(d<=D*2**(-l)).astype(float)
            rc=[0,.2,.3,.4,.6,.8] if b>2 else [0,.4,.6,.8,1.,1.2]
            table=[]
            for r in rc:
                e,m=scan(u,2**(-r*w))
                table.append((round(e[-1],4),round(e[-1]+r*f,4),round(2*e[-1]-e[h//2-1]+r*f,4)))
            print(l,table,flush=True)
if __name__=="__main__":
    with compile_local("projection_trial",("-march=native",)) as lib:
        tests(lib)
