"""Finite checks for blocks of length n on several scales."""
from random import Random


def W(x):
    return sum(i*((1 << i) & x) for i in range(x.bit_length()))


def nu(x):
    assert x
    return (abs(x) & -abs(x)).bit_length()-1


def differences(rng):
    for _ in range(2500):
        s = rng.randrange(2,9)
        p = 1+((2*rng.randrange(-25,25)+1) << s)
        a = rng.randrange(-5,6) << (2*s+1)
        q = rng.randrange(1,50,2)
        z = 1
        steps = [rng.randrange(1,20) for _ in range(rng.randrange(1,6))]
        b = sum(nu(x)+s for x in steps)
        mod = 1 << (b+1)
        inv = pow(q,-1,mod)
        v = [z]
        for i in range(sum(steps)):
            z = z*((q+(p-1))+a*i)*inv % mod
            v.append(z)
        for h in steps:
            v = [(x-y) % mod for x,y in zip(v[h:],v)]
        assert v == [1 << b]
    print('rational slope differences',2500)


def matrices(rng):
    total = 0
    for _ in range(400):
        R = rng.randrange(1,7)
        j = rng.randrange(0,14)
        B = 1 << rng.randrange(1,30)
        q = rng.randrange(1,20,2)
        p = [rng.randrange(-99,100) for _ in range(R+1)]
        a = [rng.randrange(-99,100) for _ in range(R+1)]
        X = [[rng.randrange(B) for i in range(j+2)] for u in range(R)]
        def extra(M, u, i):
            return sum((p[r]+i*a[r])*M[u+r-R][i] for r in range(R-u,R))
        Y = [[(q*X[u][i+1]+(p[R]+i*a[R])*X[u][i]+extra(X,u,i)) % B
              for i in range(j+1)] for u in range(R)]
        back = []
        # Fix an entire first column, then solve by residue u, then by i.
        for u in range(R):
            row = [X[u][0]]
            for i in range(j+1):
                v = Y[u][i]-(p[R]+i*a[R])*row[-1]-extra(back,u,i)
                row.append(v*pow(q,-1,B) % B)
                total += 1
            back.append(row)
        assert X == back
    print('triangular rank pivots',total)


def paths(rng):
    count = wrap = neg = fixed = upper = 0
    for n,R in ((2,2),(3,2),(4,2),(2,3),(3,3),(2,4)):
        for _ in range(3):
            a = [rng.randrange(-3,4) for _ in range(R)]+[32]
            q = rng.randrange(1,8,2)
            p = [rng.randrange(-17,17) for _ in range(R)]+[-5*q]
            k = sum(a[i] << (n*i) for i in range(R+1))
            M = (q << k)+sum(p[i] << (n*i) for i in range(R+1))
            x = rng.randrange(1,M+1)
            states, stream = [x], [0]
            T = 4
            for r in range(1,(T+1)*(k+(R+1)*n)+1):
                b,x = divmod(2*x-1,M+r)
                x += 1
                assert b in (0,1)
                states.append(x)
                stream.append(stream[-1]*2+b)
            def word(pos,h):
                return stream[pos+h]-(stream[pos]<<h)
            for h in range(1,n+1):
                for j in range(T):
                    for u in range(R):
                        for i in range(j+1):
                            v = R*(j-i)+u
                            pos = i*k+v*n
                            s = M+pos+h
                            X = word(pos,h)
                            E = states[pos+h]-q*word(pos+h,k)
                            Y = W(X)-s*X-q*word(pos+k,h)
                            bound = abs(p[0]+i*a[0]+v*n+h)+2+q
                            for r in range(1,R+1):
                                b = p[r]+i*a[r]
                                E -= b*word(pos+h,r*n)
                                Y -= b*word(pos+r*n,h)
                                bound += abs(b)
                                group,rem = divmod(v+r,R)
                                if r < R and i+group > j:
                                    assert rem < u
                                    wrap += 1
                                elif r == R:
                                    assert rem == u and i+group == j+1
                                else:
                                    assert i+group == j and rem > u
                                    fixed += 1
                            assert (Y-E)%(1<<h)==0 and abs(E)<=bound
                            assert 0 <= (states[pos]<<h)//(M+pos)-X <= 1
                            count += 1
                            neg += E < 0
                            upper = max(upper,abs(E))
    print('path identities',count,'negative errors',neg,'max abs error',upper)
    print('lower shifts crossing group',wrap,'within group',fixed)


if __name__ == '__main__':
    rng = Random(20261226)
    differences(rng)
    matrices(rng)
    paths(rng)
