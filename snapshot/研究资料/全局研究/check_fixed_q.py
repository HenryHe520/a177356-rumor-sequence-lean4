"""Exact tests for binary slope identities, Fourier factors and matched words."""
from math import gcd, cos, pi, log2
from fractions import Fraction
from check_slopes import q_rho
from check_information import w
from random import Random
import cmath

def v(q):
    return (q&-q).bit_length()-1

def qdata(limit):
    count=shift=0
    for q in range(3,limit+1,2):
        rows=[q_rho(p,q) for p in range(q)]
        h=q.bit_length()-1
        for p in range(q):
            count+=1
            z=rows[p]
            assert rows[(2*p)%q]==2*z-2*p
            a,u=divmod(p<<h,q)
            assert z*2**h==h*p*2**h+rows[u]-q*w(a)
            if gcd(p,q)==1:
                d=abs(z-round(z))
                assert d>0
                if d<=Fraction(1,q):
                    seen=set();j=0
                    while d*q*2**j<=1:
                        x=(p<<j)%q
                        assert x not in seen
                        seen.add(x)
                        assert abs(rows[x]-round(rows[x]))==d*2**j
                        j+=1;shift+=1
        if q in (3,7,15,31,63,127,157,255):
            print('q',q,'all within 1/q',sum(abs(x-round(x))<=Fraction(1,q) for x in rows),
                  'exact integral',sum(x.denominator==1 for x in rows))
    print('exact slope identities',count,'near-integer shift checks',shift)

def identities():
    cnt=0
    rand=Random(261)
    for L in range(2,10):
        R=1<<L
        for _ in range(60):
            q=R+2*rand.randrange(R//2)+1
            f=rand.randrange(1,R)
            e=rand.randrange(-R,R)
            V=sum((f*q>>i&1)!=(f*q>>(i-1)&1) for i in range(1,L-1))
            d=[(q*(e+j*f)<<j)%R for j in range(L)]
            ds=sum(min(x,R-x)**2 for x in d)
            assert V*R*R<=144*ds
            z=sum(cmath.exp(2j*pi*((q*(e*a+f*w(a)))%R)/R) for a in range(R))/R
            z1=1.
            for x in d:z1*=abs(cos(pi*x/R))
            assert abs(abs(z)-z1)<1.e-11
            assert z1<=2.**(-7*V/144)+1.e-12
            cnt+=1
    print('Fourier products and bit changes',cnt)

def near_block():
    checks=0
    for q in range(9,128,2):
        qtab=[q_rho(p,q) for p in range(q)]
        for f in (1,2,3,5):
            for K in range(2,q.bit_length()):
                scale=1<<K
                s=Fraction(f*q,scale)
                A=round(s);eps=s-A
                if eps==0:continue
                ratio=s/abs(eps)
                J=0
                while 2**(J+1)<=ratio:J+=1
                for d in range(min(J,K)+1):
                    cells={}
                    j=J-d
                    for p in range(q):
                        a,u=divmod(p*scale,q)
                        P=f*p-A*a
                        phi=Fraction(f,scale)*qtab[u]-eps*w(a)
                        assert phi-f*qtab[p]==A*w(a)-K*f*p
                        key=(a>>d,P,(u<<j)//q)
                        if key in cells:
                            b,x=cells[key]
                            assert abs(phi-x+J*eps*(a-b))<=6*abs(eps)*(1<<d)
                            checks+=1
                        cells[key]=a,phi
    print('local block comparisons',checks)

def words():
    patterns=0;periods=0
    for t in range(8,141,3):
        for r in range(1,t+1,3):
            z=[r];letters=[]
            for n in range(t+1,t+512):
                q,x=divmod(2*z[-1],n)
                if x==0:break
                z.append(x);letters.append(q)
            for i in range(min(30,len(letters))):
                for P in range(1,min(len(letters)-i,44)):
                    L=0
                    while i+P+L<len(letters) and letters[i+L]==letters[i+P+L]:L+=1
                    if L<2:continue
                    u=t+i
                    H=u+P+L+2
                    J=(H-1).bit_length()
                    K=L-J
                    if K<1:continue
                    alpha=Fraction(z[i+P]-z[i],P)
                    p,q=alpha.numerator,alpha.denominator
                    g=P//q
                    E=[(z[i+P+k]-z[i+k])//g for k in range(L+1)]
                    assert all(0<=x<=q for x in E[:K+1])
                    I=[q*z[i+k]-(u+k)*E[k] for k in range(L+1)]
                    assert all(b==2*a-2*e for a,b,e in zip(I,I[1:],E))
                    assert abs(I[K])<=4*H
                    if q>>v(q)>1:
                        assert abs(I[0]-q_rho(p,q))*(1<<K)<=6*H
                        periods+=1
                    elif K>=v(q):
                        endpoint=I[v(q)]-(2*q if E[v(q)]==q else 0)
                        assert endpoint and abs(endpoint)*2**(K-v(q))<=6*H
                    patterns+=1
    print('nontrivial matched prefix comparisons',patterns,'odd-part comparisons',periods)

if __name__=='__main__':
    qdata(255)
    identities()
    near_block()
    words()
