"""Exact tests of constant-alphabet balanced words. All inputs here are integers."""
from itertools import product
from random import Random


def binary(x, h):
    assert 0 <= x < 1 << h
    return [(x >> j) & 1 for j in reversed(range(h))]


def val(a):
    z = 0
    for x in a:
        z = 2*z+x
    return z


def propagate(s, x, es):
    xs = [x]
    for i, e in enumerate(es, s+1):
        xs.append((2*xs[-1]+e) % i)
    return xs


def controls(lam, ks, tail):
    """Carry and physical input, backward from prescribed right carry."""
    c = [tail]
    es = []
    for k in reversed(ks):
        p = (c[-1]+lam*k+1)//2
        e = 2*p-c[-1]
        assert e in (lam*k, lam*k+1)
        es.append(e)
        c.append(p)
    return c[::-1], es[::-1]


def pad(lam, start):
    h = (lam-1).bit_length()
    q = (((start-1) << h)+lam-1)//lam
    ks = binary(q, h)
    c, es = controls(lam, ks, 1)
    assert c[0] == start
    return ks, es


def transport(s, lam, bits):
    # First lift on changing modulus, then fix the alphabet from the right.
    C = [1]
    ks = []
    for i, e in enumerate(bits, s+1):
        k, y = divmod(2*C[-1]-e-1, i)
        C.append(y+1)
        ks.append(k)
        assert k in (0, 1)
    q = min(C[-1], lam)
    c, es = controls(lam, ks, q)
    assert c[0] == 1
    assert all(0 <= a-b <= s+len(bits)+1-lam for a,b in zip(C,c))
    kpad, epad = pad(lam, q)
    assert controls(lam, ks+kpad, 1)[1] == es+epad
    return C, c, es, epad


def test_transport():
    tot = valid = nmerge = okmerge = changed = 0
    for s in (7, 11, 22, 37, 68):
        for lam in sorted({(s+1)//2, s-1, s}):
            for h in range(1, 8):
                for bits in product((0, 1), repeat=h):
                    C, c, es, epad = transport(s, lam, bits)
                    dest = {}
                    for x in range(s):
                        X = propagate(s,x,bits)
                        A = propagate(s,x,es)
                        before = True
                        for j,(u,v,a,b) in enumerate(zip(X,A,C,c)):
                            tot += 1
                            before &= u+a-b < s+j
                            if before:
                                assert v == u+a-b
                                valid += 1
                                changed += (v != u)
                            if (j,u) in dest:
                                nmerge += 1
                                if before:
                                    okmerge += 1
                                    assert A[-1] == dest[(j,u)]
                            if before:
                                dest[(j,u)] = A[-1]
    print('transport positions',tot,'within corridor',valid,'nontrivial',changed)
    print('pair comparisons',nmerge,'both in corridor until equal',okmerge)
    assert okmerge > 1000 and valid > changed > 1000


def test_parameters():
    total = intervals = 0
    for lam in range(2, 96):
        for start in range(1, lam+1):
            pad(lam,start)
            intervals += 1
        for h in range(1, 10):
            for q in range(1,(1 << h)//lam+1):
                c, es = controls(lam, binary(q,h), 0)
                assert c[0] == 1 and val([-1]+es) == 0
                assert val([e % lam for e in es]) == (1 << h)-lam*q
                total += 1
    print('end padding',intervals,'balanced parameters',total)



def finish(s, lam, x, h):
    """Construct final word. Exact DP keeps the initial run of 2 minimal."""
    pre = (s+2*h+10).bit_length()+1
    u = s+pre
    m = u+h
    Y = [x+1]
    for i in range(s+1, u+1):
        Y.append(1+(2*Y[-1]-1) % i)
    z = Y[-1]
    dp = {m: (1, [2])}
    for i in range(m-1,u,-1):
        fresh = {}
        for y,(run,word) in dp.items():
            for a in (0,1,2):
                v = y+i*a
                if v % 2 or not 2 <= v <= 4*(i-1)+6:
                    continue
                b = run+1 if a == 2 else 0
                if b > 2:
                    continue
                v //= 2
                if v not in fresh or fresh[v][0] > b:
                    fresh[v] = (b, [a]+word)
        dp = fresh
    if z not in dp:
        return
    word = dp[z][1]
    for i,a in enumerate(word,u+1):
        Y.append(2*Y[-1]-i*a)
    assert Y[-1] == 0 and min(Y[:-1]) >= 1
    ks = [0]*pre+[int(a != 0) for a in word]
    c, es = controls(lam, ks, 0)
    assert c[0] == 1
    good = all(0 <= y-v < s+j for j,(y,v) in enumerate(zip(Y,c)))
    if lam > 3*m/4 and (u+1)/8 > m-lam+2:
        assert good
    if good:
        assert propagate(s,x,es) == [y-v for y,v in zip(Y,c)]
        return es, word


def test_finish():
    count = 0
    for s in (26,64,126,256,512,1024):
        lam = s-1
        J = 0
        for x in sorted({0,1,2,3,4,7,s//4,s//2,s-3,s-2,s-1}):
            for h in range(2*s.bit_length(),6*s.bit_length()+16):
                found = finish(s,lam,x,h)
                if found:
                    count += 1
                    J += 1
                    break
        print('singleton',s,'lambda',lam,'successes',J)
    assert count >= 45


def whole(t, lam, seed):
    # A small finite example. At each stage try transported words, then a
    # binary high-digit word if more reduction is needed. No asymptotic bound.
    rng = Random(seed)
    es = [-1]
    s = t+1
    r = {(2*x-1)%s for x in range(t)}
    h = t.bit_length()+3
    passes = 0
    via = 0
    while len(r)>1 and passes < 5*t:
        best = None
        for j in range(100):
            a = [rng.randrange(2) for _ in range(h)]
            if j < 60:
                _, _, e, p = transport(s,lam,a)
                cand = e+p
            else:
                tail = rng.randrange(1,lam+1)
                # Start at 1 by placing a short all-low prefix.
                n = (lam-1).bit_length()
                cand = controls(lam,[0]*n+a+pad(lam,tail)[0],1)[1]
            R = {propagate(s,x,cand)[-1] for x in r}
            score = len(R), len(cand)
            if best is None or score < best[0]:
                best = (score,cand,R,j)
        _, cand, R, j = best
        via += j < 60
        passes += 1
        r = R
        s += len(cand)
        es.extend(cand)
    if len(r) != 1:
        return
    x = next(iter(r))
    # Try every suffix length using the exact carry DP.
    states = {(1,x):[]}
    for i in range(s+1,s+140):
        nxt = {}
        for (c,y),p in states.items():
            for e in (0,1,lam,lam+1):
                v = 2*c-e
                if not 0 <= v <= lam:
                    continue
                u = (2*y+e)%i
                if (v,u) == (0,0):
                    es += p+[e]
                    assert val(es) == 0
                    assert all(propagate(t,z,es)[-1] == 0 for z in range(t))
                    assert set(es[1:]) <= {0,1,lam,lam+1}
                    print('whole',t,'lambda',lam,'blocks',passes,'transported',via,
                          'end',t+len(es),'first',es[:12],'tail',es[-8:])
                    return es
                if v > 0 and (v,u) not in nxt:
                    nxt[(v,u)] = p+[e]
        states = nxt


if __name__ == '__main__':
    test_parameters()
    test_transport()
    test_finish()
    words = [whole(t,lam,20261226+t) for t,lam in
             [(10,8),(26,23),(42,40),(64,60),(96,90),(128,126)]]
    print('whole witnesses',sum(bool(w) for w in words))
    assert sum(bool(w) for w in words) >= 3
