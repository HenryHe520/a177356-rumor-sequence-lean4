"""Test the affine cycle at each signed elementary difference and check ray hits."""
from math import gcd, lcm
from fractions import Fraction as F
from random import Random
from check_ray_lifts import rho, sw, order, val


def fastpath(t,r,h,B,z):
    assert 1 <= r < t
    for i in range(1,h+1):
        a,r=divmod(2*r,t+i)
        assert a == ((B >> (h-i)) & 1)
        if i<h:
            assert r > z
    assert r == z


def width(q,p,eps):
    v=val(q)
    q0=q >> v
    P=order(q0)
    b,j=min(((-eps*p*pow(2,j,q0))%q0,j) for j in range(P))
    return v,q0,P,b,j


def cycles():
    total=passed=hits=wide=cases=extended=0
    for q in range(3,121):
        for p in range(1,q):
            if gcd(p,q)!=1 or (q & (q-1)) == 0:continue
            for eps in (-1,1):
                v,q0,P,b,j=width(q,p,eps)
                R=(p%q0)*((1<<P)-1)//q0
                T=q0*sw(R,P)+P*(p%q0)
                head=q0*sw(p//q0,v)+v*(p%q0)
                assert T==q0*((1<<P)-1)*rho(F(p%q0,q0))
                if eps<0 and (p,q) in [(3,17),(3,35),(7,39),(9,91),(25,117)]:
                    print('slope',p,q,'P',P,'width',b,'T mod b',T%b,flush=True)
                for bb in (b,b+2*q0):
                    # Only use a small extended sample for the large moduli.
                    if bb!=b and (p*q+eps)%13:continue
                    total+=1
                    c=eps*bb
                    assert bb%2==1
                    z=(3*p+q)%7
                    a=v+j+P*((24+v+P-1)//P)
                    h=a
                    B=((p << (h-v))+c)//q0
                    assert 0<B<1<<h and B%2==1
                    Z=sw(B,h)+z
                    C=q0*Z*pow(2,-(h-v),bb)%bb
                    s0=(-q0*Z*pow(c,-1,1<<v))%(1<<v)
                    seen=set()
                    for l in range(bb*(1<<v)+1):
                        pair=C,s0
                        if pair in seen:break
                        seen.add(pair)
                        if l < 4:
                            D=((p << (h-v))+c)//q0
                            z1=sw(D,h)+z
                            assert (C-q0*z1*pow(2,-(h-v),bb))%bb==0
                            assert (c*s0+q0*z1)%(1<<v)==0
                            cases+=1
                        C=pow(2,-P,bb)*(C+T+((1<<P)-1)*head)%bb
                        s0=(s0-P)%(1<<v)
                        h+=P
                    criterion=(v==0 or P%2) and gcd(T,bb)==1 and pow((1<<P)-1,bb,bb)==0
                    assert (len(seen)==bb*(1<<v))==criterion
                    passed+=int(criterion)
                    wide+=int(criterion and bb>1)
                    extended+=int(bb!=b)
    print('cycles',total,'full',passed,'full width > 1',wide,
          'extra differences',extended,'direct mod checks',cases,flush=True)


def samples():
    rng=Random(177356278)
    n=success=fixed=even=through=0
    for i in range(2600):
        q=rng.randint(3,140)
        p=rng.randint(1,q-1)
        if gcd(p,q)!=1 or (q & (q-1))==0:continue
        d=q*rng.choice((1,1,2,7,12,25))
        s=rng.randrange(d)
        x=F(p,q)
        J=rng.randrange(-3,5) + int(x*s)-x*s
        eps=1 if J>rho(x) else -1
        v,q0,P,b,j=width(q,p,eps)
        h=v+j+P*((80+P-1)//P)
        c=eps*b
        w=b*d//q0
        for H in (h,h+P,h+3*P):
            B=((p << (H-v))+c)//q0
            sh=sw(B,H)
            z=int((1<<H)*(x*s+J)-s*B-sh)%w
            t=int((q0*((1<<H)*J-sh-z))/c)
            assert (t-s)%d==0 and (x*t+J).denominator==1
            for k in (0,3):
                a=t-eps*k*d
                fastpath(a,int(x*a+J),H,B,z+k*w)
                n+=1
            success+=int(z==0)
            even+=int(v>0)
        if v:continue
        y=rho(x)/x
        assert y.denominator%2
        R=lcm(q,order(q*y.denominator))
        L=R*((80+R-1)//R)
        if L>4096:continue
        T=int(y*((1<<L)-1))-L
        assert T%q==0
        fastpath(T,T*p//q,L-val(p),int(x*((1<<L)-1))>>val(p),0)
        through+=1
    print('ordinary ray walks',n,'unshifted zeros',success,'even denominators unshifted',even,
          'through origin',through,flush=True)


if __name__=='__main__':
    cycles()
    samples()
