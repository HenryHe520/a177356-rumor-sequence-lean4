"""Independent integer checks for the two-gap argument. Use python -B."""
from collections import Counter
from itertools import combinations
from math import log2

def audit_terms(T, pairs, stats):
    terms = sorted((e, c) for e, c in pairs if e < T)
    assert terms and terms[0][0] == 0 and all(c > 0 for _, c in terms)
    stats["products"] += 1
    stats["terms"] += len(terms)
    U = max(c for _, c in terms)
    carry = total = last_sum = last_h = 0
    for i, (e, c) in enumerate(terms):
        g = last_h
        h = (terms[i+1][0] if i+1 < len(terms) else T) - e
        total += c << e
        if h:
            Q, rem = divmod(total, 1 << e)
            assert not rem and Q and Q % (1 << h) == 0
            last_sum += Q
            if g:
                assert (Q-c) << g == carry
                assert min(c % (1 << h), (-c) % (1 << h)) << g <= carry
                stats["two_gaps"] += 1
            carry = Q
        else:
            stats["ties"] += 1
        last_h = h
    assert last_sum <= 2 * len(terms) * U
    assert total % (1 << T) == 0
    stats["max_T"] = max(stats["max_T"], T)


def check(n, m, D, stats):
    L = m-n
    s = len(D)
    assert m not in D
    assert m + 2 + sum(i << (m-i) for i in D) == 1 << (L+1)
    assert (m+3)**(s+1) >= 1 << (L+1)
    x = n
    stats["solutions"] += 1
    cuts = 0
    for i in range(n+1, m+1):
        x *= 2
        if i not in D:
            assert x >= i
            x -= i
        elif x >= i:
            cuts += 1
            j = i
            delta = j + 2 - x
            assert delta in (1,2)
            if n < 8:
                continue
            t, h = m-j, j-n+1
            A = {j-d for d in D if d <= j}
            B = {m-d for d in D if d > j} | {0}
            alpha = {a:j-a+delta*(a==0) for a in A}
            gamma = {b:m-b+2*(b==0) for b in B}
            E, F = (sum(1 << a for a in X) for X in (A,B))
            assert sum(c << a for a,c in alpha.items()) == 1 << h
            assert sum(c << b for b,c in gamma.items()) == delta << t
            terms = [(a+b, gamma[b]-alpha[a]) for a in A for b in B]
            assert all(1 <= c <= L+2 for _,c in terms)
            assert (delta*E << t) == (F << h) + sum(c << e for e,c in terms)
            assert (L+3)**((len(A)+1)*len(B)) >= 1 << t
            if h >= t:
                z = sum(a>=t for a in A)
                assert 1 << max(0,L-2*t) <= (2*(m+2))**(z+1)
                audit_terms(t, terms, stats)
        assert (x==0) if i==m else (0 < x < i+2)
    if cuts:
        stats["nongreedy"] += 1
        stats["cuts"] += cuts


def from_omissions():
    stats = Counter()
    # Reverse omission distances from the last index determine m exactly.
    for L in range(1, 39):
        for s in range(L if L<=19 else 5):
            for R in combinations(range(1,L),s):
                stats["patterns"] += 1
                den = 1 + sum(1 << a for a in R)
                m, r = divmod((1<<(L+1))-2 + sum(a << a for a in R), den)
                if not r and m > L:
                    check(m-L,m,{m-a for a in R},stats)
    print("omission subsets",dict(sorted(stats.items())),flush=True)


def forward():
    stats = Counter()
    for n in range(8, 2049):
        stack = [(n,n,())]
        while stack:
            i,x,D = stack.pop()
            if i == n+220:
                continue
            j = i+1
            w = 2*x
            if w <= j+1:
                stack.append((j,w,D+(j,)))
            if w == j:
                check(n,j,set(D),stats)
            elif w > j:
                stack.append((j,w-j,D))
    print("forward",dict(sorted(stats.items())),flush=True)


if __name__ == "__main__":
    from_omissions()
    forward()
