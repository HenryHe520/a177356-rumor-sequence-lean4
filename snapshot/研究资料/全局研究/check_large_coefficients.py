"""Arithmetic and endpoint checks for the large-ratio branch rule."""
from fractions import Fraction
from itertools import product

def W(n):
    return sum(i<<i for i in range(n.bit_length()) if n>>i&1)
def marks(x):
    return {i%2 for i in range(6) if ((x>>i)^(x>>(i+1)))%2==0}
def signed(x):
    return sum((i+1)*(1<<i) for i in range(7) if x>>i&1)

def main():
    pairs=[]
    for u in range(128):
        v=(signed(u)-1)%128
        if len(marks(u))<=1 and len(marks(v))<=1:
            assert (u>>3^u>>4)%2==0 and (v^v>>1)%2==0
            pairs.append((f'{u:07b}',f'{v:07b}'))
    assert len(pairs)==2
    print("low seven",pairs)
    for i in range(1,65537):
        assert W(i)-W(i-1)==2*(i&-i)-2
    print("W jumps",65536)
    def bound(j,b):
        f=2+Fraction(b-1,2)+Fraction(b-3,8)-Fraction(4,1<<b)
        c=(j+b-1)*(1<<(j+1))+Fraction(4,1<<b)
        return c/f
    choices=[(bound(2,b),b) for b in range(3,100)]
    R,b=min(choices)
    assert R==Fraction(897,77)
    print("threshold",R,"b",b)
    n=0
    for i in range(1<<12):
        x=Fraction(i,1<<12)
        y=12*x-Fraction(W(i),1<<12)
        for d in (4,6,9):
            assert y<=d*x+Fraction(2,1<<d)
        if x>=Fraction(1,2):
            assert y<=6*x+Fraction(1,32)-Fraction(5,2)
            assert 2*x+y>=Fraction(3,2)
        if x>=Fraction(1,8):
            assert y<=6*x+Fraction(1,32)-Fraction(3,8)
            assert 2*x+y>=Fraction(5,8)
        n+=1
    print("dyadic tails",n)
if __name__=='__main__':
    main()
