"""Independent exact-integer checks for A177356 H1 round 24. Python 3."""
from collections import Counter
from itertools import combinations

def path(T, cap):
    z = 1
    visits = [T]
    for i in range(1, cap+1):
        z = (2*z) % (T+i)
        if not z:
            return visits, T+i
        if z == 1:
            visits.append(T+i)
    return visits, None

def grid(T,h):
    z,c,d=1,0,0
    for i in range(1,h+1):
        b,z=divmod(2*z,T+i)
        c,d=2*c+b,2*d+i*b
    assert z==1 and c%2==1 and (1<<h)==T*c+d+1
    assert (T+1)*c < (1<<h) <= (T+h+1)*c
    return c

def test_pairs():
    count=pairs=0
    longest=()
    for T in range(1,1025):
        seq,death=path(T,500000)
        assert death is not None
        if T==75:
            assert seq==[75,431,1503,2943,6059,6619] and death==12230
        if len(seq)>len(longest):
            longest=tuple(seq)
        count+=len(seq)-1
        for i,j,k in combinations(seq,3):
            assert (i+1)*(j+1)<(k-i)*(1<<max(j-i,k-j))
            pairs+=1
    print("T=1..1024, all reached 0; returns, checked triples:",count,pairs)
    print("Longest list of unit visits (first tie):",longest)

def scan():
    counts=Counter()
    # All returns, not only first ones, at the stated horizon.
    for m in range(5,18):
        N=1<<m
        H=3*m
        for T in range(N,2*N):
            seq,_=path(T,H)
            for U in seq[1:]:
                h=U-T
                a=grid(T,h)<<(H-h)
                assert 0<a and (T+1)*a<1<<H<=(U+1)*a
                counts[m]+=1
        print("dyadic m, horizon, returning pairs:",m,H,counts[m])
    print("total (T,h) checked:",sum(counts.values()))

def window(N,L,d,H,m,q):
    return (N>=1 and m>=1 and (1<<d)*(L+d)<N*N
            and (N+L+d)*(q+1)<(1<<d) and 2*(N+L+d)<m*m*q
            and (L*L+2*L)*(1<<max(0,H-d))<=N)

def parameters():
    tested=0
    for m in list(range(4096,4353))+[8191,8192,8193,16384,100000]:
        a=(64*m-1).bit_length()-1
        L,d,H,q=6*(3*m-3*a),2*m-a,3*m-3*a,1<<(m-a-3)
        for N in (1<<m,(1<<(m+1))-1):
            assert window(N,L,d,H,m,q)
            tested+=1
    print("Explicit window checks:",tested)
    # Real unit return in the asymptotic range, no repeated-return assumption.
    h=4100
    T=(1<<h)-1-h
    assert T%16==11
    assert path(T,h)==([T,T+h],None) and grid(T,h)==1
    m=T.bit_length()-1
    a=(64*m-1).bit_length()-1
    print("T=2^4100-4101, first return, six-gap cutoff:",h,3*m-3*a)
    # More economical, independent numerical parameters for a smaller scale.
    N=1<<128
    H=347
    L,d=6*H,244
    q=((1<<d)-1)//(N+L+d)-1
    while H>300 and not window(N,L,d,H,128,q):
        H-=1
        L=6*H
    assert window(N,L,d,H,128,q)
    print("Window at N=2^128, L,d,H,m,q:",L,d,H,128,q)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    test_pairs()
    scan()
    parameters()
