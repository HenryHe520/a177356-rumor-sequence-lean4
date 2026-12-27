"""Rational upper sums for the variation constant. No quadrature package."""
from fractions import Fraction as F

def atan_part(n,m):
    # Alternating series for atan(1/n).
    return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(m))

def bound(M):
    D=10**16
    z=0
    total=D
    for j in range(1,6*M):
        # tanh(j/M)<=z/D via addition and tanh(1/M)<=1/M.
        num=D*(M*z+D)
        den=M*D+z
        z=min(D,(num+den-1)//den)
        n1=D*8*M*M*z
        d1=j*(8*M*D+5*j*z)
        n2=D*40*M*M*z*z
        d2=64*M*M*D*D+25*j*j*z*z
        total+=max((n1+d1-1)//d1,(n2+d2-1)//d2)
    tail=atan_part(F(15,4),11)
    pi_low=16*atan_part(5,8)-4*atan_part(239,3)
    assert pi_low>F(314159,100000)
    C=(F(total,D*M)+tail)/F(314159,100000)*F(13,8)
    print("M",M,"sum numerator",total,"rational bound",C,"decimal",float(C))
    return C

if __name__=='__main__':
    for m in (512,2048,8192):
        assert bound(m)<F(94,100)
