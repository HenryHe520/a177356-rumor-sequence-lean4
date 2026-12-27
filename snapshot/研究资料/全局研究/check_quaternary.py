"""Integer-only certificates for the alternating-stretch obstruction.
No dependence on scan_four.c, which was used to try ranges before this check.
"""
from fractions import Fraction


def allowed(w,n):
    # all starting indices of doubled letters have one parity
    return len({i%2 for i in range(n-1) if (w^(w>>1)) & (1<<i) == 0})<=1


def seam(w,n):
    return (sum((j+1)*(w & (1<<j)) for j in range(n))-1) % (1<<n)


def boxes(p,f,limit):
    j=(2*(p+1))%3
    rem=(6*f-7+3*j)%9
    S={i for i in range(-5,3*p+1) if i%9==rem}
    for n in range(1,limit+1):
        T=set()
        for w in S:
            for a in (0,1):
                left=4*w+9*(2*n-1)*a
                for v in (left,left-9*p):
                    if -5-6*n<=v<=3*p:
                        T.add(v)
        S=T
        if not S:
            return n
    return None


def main():
    print("Admissible 7-bit pairs")
    pairs=[(w,seam(w,7)) for w in range(128) if allowed(w,7) and allowed(seam(w,7),7)]
    for u,v in pairs:
        print(f"{u:07b} {v:07b}")
    assert pairs==[(37,76),(90,51)]
    print("Check the two forbidden periodic residues")
    for s in (1,2):
        assert all(any(((s*2**j*d)%9) in (1,8) for j in range(6))
                   for d in range(1,9) if d%3)
    print("p=1 depths",boxes(1,0,8),boxes(1,1,8))
    assert boxes(1,0,8)==boxes(1,1,8)==8
    chosen=[]
    for p in range(1,3201,2):
        n=boxes(p,0,256)
        if n is None:
            continue
        assert n==boxes(p,1,256)
        t=(p.bit_length()-1)//2
        chosen.append((Fraction(p,4**t),p,n))
    chosen.sort()
    assert chosen[0][0]==1
    cycle=chosen+[(Fraction(4),4,8)]
    ratio,left,right=max((v[0]/u[0],u[0],v[0]) for u,v in zip(cycle,cycle[1:]))
    print("successful p",len(chosen),"max ratio",ratio,"between",left,right)
    assert ratio<Fraction(1009,1000)
    print("depth counts by maximum rank")
    for cut in (8,16,32,64,128,256):
        print(cut,sum(n<=cut for _,_,n in chosen))
    print("all certificates passed")


if __name__=='__main__':
    main()
