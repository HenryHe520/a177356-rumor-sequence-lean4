"""Exact finite mean check for a biased reference on a known phase modulo 8.
Reference bits are a deterministic mask on the eight residues, with independent
binary errors of probability 1/8. The start phase is uniform.
"""
from fractions import Fraction
from construct_window_controls import weight

def words(h,s,one):
    # input s is the FINAL phase
    q=[1]
    for j in range(h):
        p=7 if ((s-j)%8)==one else 1
        q=[a*(8-p) for a in q]+[a*p for a in q]
    return q

def check(H=11):
    print('h, position of high bit, E(new matches), E(total), P(no extra match)')
    for one,shape in [(2,Fraction(41,16)),(6,Fraction(23,16))]:
        expected=Fraction(1)
        for h in range(1,H+1):
            n=1<<h
            den=n*8**h
            w=[weight(i) for i in range(n)]
            q=[words(h,s,one) for s in range(8)]
            total=add=single=0
            for s in range(n):
                z=[(s*x-w[x])%n for x in range(n)]
                a=[0]*n
                b=[0]*n
                for x,y in enumerate(z):
                    (a if x%2==0 else b)[y]+=1
                for x,y in enumerate(z):
                    mass=q[s%8][x]
                    total+=mass*(a[y]+b[y])
                    add+=mass*(a[y] if x%2 else b[y])
                    single+=mass*(a[y]+b[y]==1)
            expected+=Fraction(add,den)
            assert Fraction(total,den)==expected
            if h>=3:assert Fraction(add,den)==shape/4
            print(h,one,Fraction(add,den),expected,'%.8f'%(single/den))

if __name__=='__main__':check()
