"""Cross-check the two event logs using the direct one-layer recurrence."""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
import ctypes as ct

from route import compile_local, here, U
from resume_route import records


def verify(lib, row):
    (s,_,x),(m,kind,end)=row
    assert 4<=s<m<2**61 and s%2==m%2==0 and 0<x<s and x%2==0
    info=(U*2)()
    arrived=lib.full_step(s,x,m,info)
    prev,y=info
    label='Z' if y==0 else ('U' if prev==1 else 'V') if y==2 else '-'
    assert arrived==m and kind==label and end==(y or 2), (row,arrived,prev,y,label)
    assert 2*prev%m==y
    return m,kind,prev,y,end


def main():
    checkpoints=[(4,'start',2)]
    for name in ['canonical.log','canonical_continuation.tsv']:
        checkpoints+=list(records(here/name))
    assert checkpoints[-1][0]==353617531486
    pairs=list(zip(checkpoints,checkpoints[1:]))
    # Schedule the long intervals first. Exactly two independent workers.
    pairs.sort(key=lambda p:p[0][0]-p[1][0])
    with compile_local('route_verify') as lib:
        lib.full_step.argtypes=[U,U,U,ct.POINTER(U)]
        lib.full_step.restype=U
        with ThreadPoolExecutor(max_workers=2) as pool:
            facts=sorted(pool.map(lambda p:verify(lib,p),pairs))
    print('layer event previous actual continued')
    for fact in facts:
        if fact[1]!='-': print(*fact)
    print('labels',dict(Counter(x[1] for x in facts)))
    print('verified physical steps',sum(b[0]-a[0] for a,b in pairs))
    print('last',*facts[-1])
    print('OK')


if __name__=='__main__':
    main()
