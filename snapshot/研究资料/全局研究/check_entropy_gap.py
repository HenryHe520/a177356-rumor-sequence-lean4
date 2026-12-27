"""Entropy gap for two histories. All certificate decisions use integers."""
from itertools import product
from fractions import Fraction

CAP = 664
# b = floor(10**12 * 2**(1/1000)); prove the upper endpoint used below.
scale = 10**12
b = 1_000_693_387_462
assert b**1000 < 2*scale**1000 < (b+1)**1000


def correction(c, i, r, z, q, f, single=False):
    m = (1-q) if f else q
    if c == 1:
        return (-788*(q-i)+208*(z-i)-80*(r-i)
                +208*(r*q-i*z)-659*(z*m-i*q))
    conflict = r*q*(not single)-q*single
    if c == 2:
        return -589*(q-i)-589*conflict-73*(1-z-i)-190*(z*m-r)
    if c == 4:
        return -651*(q-i)-651*conflict-160*((1-r)*m-r)
    assert c == 3
    return -664*(q-i)-553*conflict-111*(m-z)-180*(z*(1-q)-r)


def entropy_certificate():
    for c in (1, 2, 3, 4):
        forced = []
        free = []
        for i, r, z in product(range(2), repeat=3):
            if c != 1 and i*r:
                continue
            for q in (0, 1):
                forced.append(correction(c, i, r, z, q, q, True))
            if i:
                continue
            for f in (0, 1):
                A, B = (correction(c, i, r, z, q, f) for q in (0, 1))
                if c == 3 and f == 0:
                    # The entropy split for auxiliary wrap signs uses slope B-A.
                    assert B-A < -222
                    assert A == 180*r-69*z
                    assert B-A == -775-553*r+180*z
                assert A < CAP and B < CAP
                # 2**((A-CAP)/1000) + 2**((B-CAP)/1000) < 1.
                # Need the lower bound for the base, as exponents are negative.
                u, v = CAP-A, CAP-B
                assert scale**u * b**v + scale**v * b**u < b**(u+v)
                free.append((A,B))
        assert max(forced) <= CAP
        print('case', c, 'single endpoints', len(forced), 'max', max(forced),
              'free pairs', len(free), 'all pass')
        print('  (A,B)', sorted(set(free)))


def dual_derivative(z, eta, theta):
    f = 1+(theta-1)*z*z
    g = 1-eta*z+theta*z*z
    return Fraction(2*(theta-1)*z, f)-Fraction(2*theta*z-eta, g)


def ratio_certificate():
    choices = []
    for s in range(1, 257):
        v = 1 << s
        for eta, theta in product((1, -1), (0, 1, -1)):
            e = abs(s*v*dual_derivative(v, eta, theta))
            if theta == -1:
                assert e == abs(Fraction(s*v*(eta-2*v+2*eta*v*v),
                                         (1-2*v*v)*(1-eta*v-v*v)))
                if s > 1:
                    assert 0 < e < 2
            if e.denominator == 1 and not e.numerator % 2:
                choices.append((s, eta, theta, int(e)))
    assert choices == [(1,1,1,2),(1,-1,0,2)]
    print('s=1..256, (s,eta,theta,e)', choices)


def tiny_graph():
    p = {(i,j): 1 for i,j in product(range(1,5), repeat=2)}
    for step in range(1, 61):
        q = dict.fromkeys(p, 0)
        for (i,j), w in p.items():
            for u,v in product(range(2),repeat=2):
                tgt = 2*i-j, 2*j-u-4*v
                if tgt in q:
                    q[tgt] += w
        p = q
        if max(p.values())**2 < 2**step:
            print('1,4 graph, steps', step, 'max paths to end', max(p.values()))
            return
    raise AssertionError


if __name__ == '__main__':
    entropy_certificate()
    ratio_certificate()
    tiny_graph()
