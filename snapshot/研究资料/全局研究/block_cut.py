"""Build singleton residues in short blocks of 2-adic valuations.
For large v=valuation(n), the only variable term crossing v is n itself."""
from functools import lru_cache

def single(d,weights):
    m=1<<d
    mask=(1<<m)-1
    a=b=1
    for x in weights:
        v=x%m
        assert v
        p=((a<<v)|(a>>(m-v)))&mask
        q=((b<<v)|(b>>(m-v)))&mask
        b=(b&~p)|(q&~a)
        a|=p
        if not b:return 0
    return b

@lru_cache(maxsize=4096)
def terms(c,d):
    out=[]
    for k in range(max(1,c-c.bit_length()),d):
        f=k+(k&-k).bit_length()-1
        if c<=f<d:
            v=(k<<max(0,k-c))>>max(0,c-k)
            out.append(-v)
    return tuple(out)

@lru_cache(maxsize=4096)
def admissible(c,d):
    return bool(single(d-c,terms(c,d)))

def check_v(v,cuts,L):
    left={0}
    for d in range(v+1,v+L+1):
        nxt=set()
        for r in left:
            for u in ((1,) if d==v+1 else (r,r+2**(d-v-1))):
                for c in reversed(cuts[-(L+1):]):
                    if c<d-L:continue
                    if c>v:continue
                    # All positive indices with f(k)>=c satisfy k>=d-v.
                    if c-c.bit_length()<d-v:continue
                    if single(d-c,terms(c,d)+(u<<(v-c),)):
                        break
                else:
                    nxt.add(u)
        if not nxt:return d
        left=nxt
    return 0

def run(end,L):
    cuts=[0]
    fail=[]
    gaps={}
    delta={}
    for v in range(1,end+1):
        if any(admissible(c,v) for c in reversed(cuts[-L:]) if v-c<=L):
            g=v-cuts[-1]
            gaps[g]=gaps.get(g,0)+1
            cuts.append(v)
        if v>=19:
            d=check_v(v,cuts,L)
            if not d:fail.append(v)
            else:delta[d-v]=delta.get(d-v,0)+1
        if len(fail)>=10:break
    print('end',end,'checked through',v,'maximum width',L,'failures',fail)
    print('base cut gaps',gaps,'extra levels beyond v',delta)
    return not fail

if __name__=='__main__':
    import sys
    assert run(int(sys.argv[1]),int(sys.argv[2]))
