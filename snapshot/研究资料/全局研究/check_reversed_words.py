"""Exact checks of both moving integer states and finite pair tables."""
from collections import Counter
import numpy as np


def number(xs):
    w = 0
    for x in xs:
        w = 2*w+x
    return w


def digits(k,q,a,z):
    s = (q<<k)+a
    states = [z]
    word = []
    for i in range(2*k):
        bit,z = divmod(2*z,s+i)
        states.append(z)
        word.append(bit)
    return states,word


def forward(k,q,a):
    M = 1<<k
    out = []
    for u in range(q*M+a-1):
        z,b = digits(k,q,a,u)
        L = [z[j]-q*number(b[j:j+k]) for j in range(k+1)]
        for j in range(k+1):
            X = number(b[j:j+k])
            assert abs(M*L[j]-(a+j)*X) <= M*(q+3)
            if j<k:
                assert L[j+1] == 2*L[j]-(a+j)*b[j]-q*b[j+k]
        assert (sum(x*((q<<k)+a+i)*(1<<(2*k-1-i)) for i,x in enumerate(b))+z[-1]) == (u<<(2*k))
        out.append(number(b))
    assert len(set(out)) == len(out)
    return np.array(out,dtype=np.int64)


def reverse(k,Q,b,sigma):
    M = 1<<k
    out = []
    cells = 0
    for u in range(Q*M+b+sigma*(2*k-1)-1):
        r,d = [0]*(2*k+1),[0]*(2*k)
        r[-1] = u
        for j in reversed(range(2*k)):
            d[j],r[j] = divmod(2*r[j+1],Q*M+b+sigma*j)
        if max(d) > 1:
            assert sigma == 1
            continue
        R = [r[j+k]-Q*number(d[j:j+k][::-1]) for j in range(k+1)]
        for j in range(k+1):
            assert abs(R[j]) <= 3*Q+abs(b)+2*k
            if j<k:
                assert 2*R[j+1] == R[j]+Q*d[j]+(b+sigma*(j+k))*d[j+k]
            for l in range(1,k-j+1):
                U = number(d[j+k:j+k+l][::-1])
                W = sum(i*(1<<i)*d[j+k+i] for i in range(l))
                assert ((b+sigma*(j+k))*U + sigma*W + R[j] +
                        Q*number(d[j:j+l][::-1])) % (1<<l) == 0
                cells += 1
        assert (-sum((Q*M+b+sigma*i)*x*(1<<i) for i,x in enumerate(d))) % (1<<(2*k)) == r[0]
        if sigma == -1:
            z,c = digits(k,Q,b-2*k+1,u)
            assert c[::-1] == d and z[::-1] == r
        out.append(number(d))
    assert len(set(out)) == len(out)
    return np.array(out,dtype=np.int64),cells


def flip(x,l):
    out = np.zeros_like(x)
    for j in range(l):
        out = 2*out+((x>>j)&1)
    return out


def pairs():
    print("k q a Q a' pairs xor-support max-xor max-diff max-(2,3) equal cells")
    for k in range(4,11):
        for q,a,Q,ap in [(1,0,1,0),(2,-k,1,k+2)]:
            A = forward(k,q,a)
            B,n = reverse(k,Q,ap+2*k-1,-1)
            C,m = reverse(k,Q,ap,1)
            assert len(C)>0
            N = 1<<(2*k)
            D = A[:,None] ^ B[None,:]
            cnt = np.bincount(D.ravel(),minlength=N)
            assert len(set(A) & set(B)) == cnt[0]
            diff = (A[:,None]-B[None,:]) % N
            diffmax = np.bincount(diff.ravel()).max()
            form = (2*A[:,None]+3*B[None,:]) % N
            fmax = np.bincount(form.ravel()).max()
            if k<=6:
                assert Counter(int(a^b) for a in A for b in B) == Counter({i:int(x) for i,x in enumerate(cnt) if x})
                assert Counter(int((a-b)%N) for a in A for b in B).most_common(1)[0][1] == diffmax
            print(k,q,a,Q,ap,D.size,np.count_nonzero(cnt),cnt.max(),diffmax,fmax,cnt[0],m+n)


def mirrors():
    print("k roots support max-mass palindrome anti-palindrome")
    for k in range(4,21):
        M = 1<<k
        z = np.arange(M-1,dtype=np.int64)
        x = np.zeros_like(z)
        for i in range(2*k):
            t,z = np.divmod(2*z,M+i)
            x = 2*x+t
        code = (x>>k)^flip(x%M,k)
        assert np.array_equal((code<<k)+flip(code,k),x^flip(x,2*k))
        c = np.bincount(code,minlength=M)
        print(k,len(z),np.count_nonzero(c),c.max(),c[0],c[-1])


if __name__ == "__main__":
    pairs()
    mirrors()
