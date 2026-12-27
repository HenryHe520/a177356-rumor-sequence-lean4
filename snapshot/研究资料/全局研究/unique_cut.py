"""A finite obstruction to a new period for the *whole* subset-sum set.
No restriction to the short strip of actual terminal states is made here."""
from collections import Counter
from origin_mask import full, direct_mask

def unique_support(n,j):
    # A set bit means exactly one representation using the nonzero entries.
    m=1<<j
    mask=(1<<m)-1
    anyset=single=1
    for k in range(j):
        v=((n-k)<<k)%m
        if not v:continue
        shifted=((anyset<<v)|(anyset>>(m-v)))&mask
        once=((single<<v)|(single>>(m-v)))&mask
        single=(single&~shifted)|(once&~anyset)
        if not single:return 0
        anyset|=shifted
    return single

def small():
    jobs=0
    for j in range(1,9):
        for n in range(1<<j):
            p=Counter({0:1})
            for k in range(j):
                v=((n-k)<<k)%(1<<j)
                if not v:continue
                z=p.copy()
                for x,c in p.items():z[(x+v)%(1<<j)]+=c
                p=z
            assert unique_support(n,j)==sum(1<<x for x,v in p.items() if v==1)
            jobs+=1
    print('independent integer-count checks',jobs)

def sieve(limit):
    # The surviving residue 0 mod 2^j does not have a visible final entry
    # at this precision. The other residues are discarded if there is a cut.
    left={0}
    print('j checked_at_j discarded_at_j left_at_j min_v_left min_unique_used')
    for j in range(1,limit+1):
        new=set()
        cnt=0
        least=None
        for n0 in left:
            for n in (n0,n0+(1<<(j-1))):
                if n:
                    v=unique_support(n,j)
                    if v:
                        cnt+=1
                        c=v.bit_count()
                        least=c if least is None else min(least,c)
                        continue
                new.add(n)
        left=new
        print(j,len(left)+cnt,cnt,len(left),min((v&-v).bit_length()-1 if v else j for v in left),least,flush=True)
    return left

def test_barrier(last):
    cnt=0
    for h in range(1,last+1):
        for t in range(0,1<<(h+1),2):
            n=t+h
            if not any(n%(1<<j) and unique_support(n,j) for j in range(1,h+1)):
                continue
            assert full(direct_mask(t,h),h)==full(direct_mask(t,h-1),h-1)
            cnt+=1
    print('direct full-period transition checks',cnt)

if __name__=='__main__':
    small()
    test_barrier(12)
    assert sieve(19)=={0}
