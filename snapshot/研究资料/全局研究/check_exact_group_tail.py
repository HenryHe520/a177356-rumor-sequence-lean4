"""Exact tree inequalities, mapping of meeting inputs to equal pairs, and log tails."""
import math
from collections import defaultdict
import numpy as np
from route import compile_local
from check_exact_word_law import draw


def exact(a, length):
    rows = defaultdict(list)
    for u in range(1 << length):
        m = 0
        for i in range(1, length+1):
            m = 2*m+(a+i)*((u >> (length-i)) & 1)
        rows[m].append(u)
    checks = 0
    p_sum = sum(2.**(-max(0, j.bit_length()-2)) for j in range(a+1,a+length+1))
    for group in rows.values():
        q = len(group)
        if q == 1:
            continue
        tests = []
        for u in group:
            branch = sorted(set(a+length+1-(u^v).bit_length() for v in group if v != u))
            for j in branch:
                L = max(0, j.bit_length()-2)
                assert a+length-j >= L
                digits = u >> (a+length-j-L)
                assert digits % (2 << L) in ((1 << L)-1, 1 << L)
            assert all(i+max(0, i.bit_length()-2) <= j for i,j in zip(branch,branch[1:]))
            tests.append(len(branch))
            checks += 1
        assert sum(2.**(-r) for r in tests) == 1
        assert sum(tests) >= q*math.log2(q)-1e-10
    for z in (1,2,3):
        moment = sum(len(g)**(z+1) for g in rows.values()) / (1 << length)
        assert math.log(moment) <= (2**z-1)*p_sum+1e-10
    # Start the signed switch at each possible index, remove all common inputs.
    result = 0
    for j in range(a+2, a+length):
        seen = defaultdict(set)
        for E in range(1 << (a+length-j-1)):
            x, y = j-1, 0
            u, v = 1, 2
            for t in range(j+2, a+length+1):
                e = (E >> (a+length-t)) & 1
                b,x = divmod(2*x+e, t)
                c,y = divmod(2*y+e, t)
                u = 2*u+b
                v = 2*v+c
            if x == y:
                seen[u,v].add(x)
                result += 1
        for (u,v), ends in seen.items():
            assert len(ends) <= a+length
            def score(w):
                return sum(i*(1 << (a+length-i)) for i in range(j,a+length+1)
                           if (w >> (a+length-i)) & 1)
            assert score(u) == score(v)
    return checks, result


if __name__ == '__main__':
    counts = [exact(a,l) for a in (0,1,3,7,11,20,37,68,113,158) for l in (8,12,14,16)]
    print('nontrivial leaves, successful inputs', *map(sum,zip(*counts)),flush=True)
    with compile_local("exact_word_law", ("-march=native",)) as lib:
        samples = draw(lib, 32768, 12)
    for j in range(5,13):
        M = samples[:, j, 0]
        top = int(M.max()).bit_length()
        tail = [int(np.sum(M >= 1 << k)) for k in range(1,top)]
        print('depth', 1<<j, 'maximum', int(M.max()), 'counts', *tail, flush=True)
