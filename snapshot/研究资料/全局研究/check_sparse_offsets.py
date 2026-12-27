"""Integer checks for sparse-offset window equations and their coverage."""
from random import Random
from collections import Counter

rng = Random(177356133)

def real(p, A, parts, a0, q, c, h, T):
    # Each tuple is (actual exponent, representative exponent, multiplier).
    k = (A << p) + sum(v << m for m, _, v in parts) + a0
    M = (q << k) + c
    E0 = max(abs(m - r) for m, r, _ in parts)
    assert min(min(m, r) for m, r, _ in parts) >= h > E0
    end = T*k + (T+2)*p + h
    need = {i*k+(j-i)*p+a+h for j in range(T) for i in range(j+1) for a in range(p)}
    z, word, rs = rng.randint(1, M), 0, {}
    for t in range(1, end+1):
        digit = (2*z > M+t)
        z = 2*z - digit*(M+t)
        assert 1 <= z <= M+t
        word = 2*word + digit
        if t in need:
            rs[t] = z

    def get(s, n):
        return (word >> (end-s-n)) & ((1 << n)-1)

    def X(j, a, i):
        return get(i*k + (j-i)*p + a, h)

    checks = Counter()
    for j in range(T):
        for i in range(j+1):
            for a in range(p):
                v = (j-i)*p + a
                t = i*k+v+h
                x = X(j, a, i)
                w = sum(g << g for g in range(h) if (x >> g) & 1)
                rhs = (M+t)*x + q*X(j+1,a,i+1) + i*A*X(j+1,a,i)
                error = rs[t] - q*get(t,k) - i*A*get(t,p)
                modified = rhs << E0
                for m, r, coeff in parts:
                    e, ar = divmod(a+r,p)
                    shift = m-r
                    y = X(j+e,ar,i)
                    actual = get(t+m-h,h)
                    assert e in (0,1) and ((ar < a) == bool(e))
                    assert actual == get(t,m) % (1 << h)
                    if shift >= 0:
                        correction = get(t+r,shift) << E0
                    else:
                        correction = -(get(t+r+shift,-shift) << (E0+shift))
                    assert ((actual << E0) - (y << (E0+shift)) - correction) % (1 << h) == 0
                    error -= i*coeff*get(t,m)
                    rhs += i*coeff*actual
                    modified += i*coeff*((y << (E0+shift)) + correction)
                    checks['wrap'] += int(e and i > 0)
                    checks['positive shift'] += int(shift>0)
                    checks['negative shift'] += int(shift<0)
                assert abs(error) <= abs(c+i*a0+v+h)+2+q+i*(A+sum(abs(v) for _,_,v in parts))
                assert (w-rhs-error) % (1 << h) == 0
                assert (((w-error) << E0)-modified) % (1 << h) == 0
                checks['equations'] += 1
    print('p, k, h =',p,k,h,dict(checks))

def cover(p, shifts, beta, J):
    F, t = {0}, 0
    while True:
        bd = {(x+m)%p for m in shifts for x in F} - F
        if len(bd) <= beta*len(F):
            break
        t += 1
        F |= bd
        assert len(F) <= (t+1)**len(shifts)
    ordered = sorted(F)
    gap = min(b-a for a,b in zip(ordered, ordered[1:]+[p+ordered[0]]))
    h = max(1, min(7,gap//2))
    assert h <= gap
    # It suffices to check counts of starts over all translates, plus
    # disjointness within one translate, invariant by cyclic translation.
    samples = {0, 1, p-1, p//2, rng.randrange(p)}
    for v in samples:
        G = {(x+v)%p for x in F}
        assert len({(x+m)%p for m in shifts for x in G}-G) == len(bd)
        seen = set()
        for a in G:
            for r in range(h):
                j = (a+r)%p
                assert j not in seen
                seen.add(j)
    count = [0]*((J+1)*p+h)
    for x in range((J+1)*p):
        count[x] += len(F)
        count[x+h] -= len(F)
    total = 0
    for x, z in enumerate(count[:(J+1)*p]):
        total += z
        if x >= h-1:
            assert total == h*len(F)
    print('p, shifts, t, size, edge, gap, coverage =',p,shifts,t,len(F),len(bd),gap,len(F)*h)

if __name__ == '__main__':
    real(10, 1, [(4,4,1),(7,7,1)], 1, 5, -179, 4, 9)
    real(12, 1, [(5,6,1),(9,8,-1)], 2, 1, 0, 5, 7)
    real(13, 1, [(7,9,-1),(10,9,1)], -3, 3, 17, 7, 6)
    cover(10007, [6185], .03, 3)
    cover(30030, [10010,18018], 0, 5)
    cover(200003, [82843,146412], .08, 2)
