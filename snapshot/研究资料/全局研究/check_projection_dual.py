"""Numerical search only. A separate integer inequality is needed for proof."""
from route import compile_local
import ctypes as ct
import numpy as np
from math import log2
import sys
from scipy.optimize import minimize

def scan(lib,D,h,u,width=1):
    f=lib.box_scan
    f.argtypes=[ct.c_int]*2+[ct.c_void_p]*2+[ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p]
    f.restype=ct.c_int
    buf=np.empty((h+4)*D*D+4*D)
    table=np.empty(h)
    grad=np.empty(D)
    def compute(w):
        y=np.ascontiguousarray(np.exp2(-w))
        assert y.shape==(D,)
        r=f(D,u,buf.ctypes.data,table.ctypes.data,h,y.ctypes.data,width,grad.ctypes.data)
        assert not r
        assert abs(grad.sum()/h-1)<1e-6
        return log2(table[-1])/h,grad/(-h)
    return compute

def shift(w):
    # w(log2) on m-bit cylinders; compute log growth and its subgradient.
    e=np.exp2(w)
    l=len(w)//2
    a=np.arange(2*l)
    u=np.ones(l)
    v=u.copy()
    for _ in range(120):
        u=(e*np.tile(u,2)).reshape(l,2).sum(1)
        v=(e*np.repeat(v,2)).reshape(2,l).sum(0)
        u/=np.max(u)
        v/=np.max(v)
    dist=np.repeat(v,2)*e*np.tile(u,2)
    return log2(dist.sum()/np.sum(u*v)),dist/dist.sum()
def evaluation(lib,D,h,b,q,m,width=1):
    u=min(D*q//b,D//2-1)
    compute=scan(lib,D,h,u,width)
    L=1<<m
    # K=b A+(q-b t)(y-x). use all projected m-cells that could overlap.
    err=max(abs(q*D-u*b),abs(q*D-(u+width)*b))
    r0=(np.arange(D)*b-err)*L//D
    r1=((np.arange(D)+1)*b+err)*L//D
    ii=np.arange(D)
    arr=np.minimum(r0[:,None]+np.arange((r1-r0).max()+1),r1[:,None])%L
    arr=np.minimum(arr,L-1-arr)
    def objective(x):
        w=x[:-1]
        theta=x[-1]
        k=arr[ii,w[arr].argmin(1)]
        y,d=compute(w[k])
        v,c=shift(np.r_[w,w[::-1]]/theta)
        g=np.bincount(k,weights=d,minlength=L//2)+c[:L//2]+c[:L//2-1:-1]
        dt=v-.6-np.dot(c,np.r_[w,w[::-1]])/theta
        return y+theta*(v-.6),np.r_[g,dt]
    return objective

def optimize(lib,D,h,b,q,m,iters,width=1):
    obj=evaluation(lib,D,h,b,q,m,width)
    L=1<<m
    init=np.zeros(L//2+1)
    init[-1]=.17
    n=0
    best=2
    def goal(x):
        nonlocal n,best
        f,d=obj(x)
        n+=1
        if f<best:
            best=f
            if n<10 or n%5==0:print(n,b,round(float(f),7),round(float(x[-1]),5),flush=True)
        return f,d
    opt=minimize(goal,init,jac=True,method="L-BFGS-B",
                 bounds=[(-.6,.6)]*(L//2)+[(.02,.5)],
                 options=dict(maxiter=iters,ftol=1e-8,maxls=9))
    x=opt.x
    print("best",D,h,b,q,m,round(float(opt.fun),7),np.round(x,5).tolist(),flush=True)

if __name__=="__main__":
    with compile_local("projection_dual",("-march=native",)) as lib:
        D,h,m,iters=map(int,sys.argv[1:5])
        for b in map(int,sys.argv[5:]):optimize(lib,D,h,b,3 if b==7 else 1,m,iters)
