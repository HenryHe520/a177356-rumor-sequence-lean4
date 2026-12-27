"""Exact earlier sources at the fast terminal S=lam*2^h."""
from collections import Counter


def pre(m, group, strict):
    result = []
    for z in group:
        for b in (0,1):
            r = z+b*m
            if r%2 == 0 and (not strict or 0 < r//2 < m-1):
                result.append(r//2)
    return result


def carry(h):
    d = {0:0}
    for m in range(1,h):
        nxt = {}
        for a,x in d.items():
            for b in (0,1):
                if (a+b*m)%2:
                    continue
                y=(a+b*m)//2
                assert y not in nxt
                nxt[y] = x+(b << (m-1))
        d=nxt
    return d


def powers(lam,h):
    if lam & (lam-1):
        return []
    v=lam.bit_length()-1
    return [v+3*(1<<k) for k in range(v+1,h.bit_length()+1)
            if h==3*(1<<k)+k-v]


def direct(lam,h,g):
    S=lam<<h
    T=S-h-g
    ans=[]
    for r in range(1,T+1):
        y=r
        for i in range(T+1,S):
            y=2*y%i
        if y==S//2:
            ans.append(r)
    return ans


def check(lam,h,table,brute=False):
    S=lam<<h
    T=S-h
    # Odd last word bit fixes the preterminal uniquely.
    real=formal=[S//2]
    for m in range(S-1,T,-1):
        formal=pre(m,formal,False)
        real=pre(m,real,True)
    expected=[lam*(2*x+1)-a for a,x in table.items()]
    assert sorted(formal)==sorted(real)==sorted(expected)
    gaps=[T+2-y for y in real]
    exponents=sorted(g.bit_length()-1 for g in gaps if (g&(g-1))==0)
    expect=powers(lam,h)
    assert [a for a in exponents if a<=h+(lam&-lam).bit_length()-2]==expect
    if exponents!=expect:
        print('extra',lam,h,exponents,expect,flush=True)
    defect=0
    gmax=h+(lam&-lam).bit_length()-3
    rows=0
    for g in range(gmax+1):
        count=relaxed=0
        for a in exponents:
            if g>=a-1:
                local=[2]
                for i in range(T-a+1,T-g,-1):
                    local=pre(i,local,False)
                count+=len(local)
                if g>=a:
                    relaxed+=len(local)
        assert len(formal)-len(real)==count,(lam,h,g,len(formal),len(real),count)
        assert len(formal)-len(extra)==relaxed if g else not relaxed
        if g==1:
            assert len(real)==(len(table) if h%2 else 2*sum((lam-a)%2==0 for a in table))
        if brute:
            U=direct(lam,h,g)
            assert [x for x in U if x < T-g]==sorted(real)
            if g:
                assert U==sorted(extra)
            rows+=T-g
        if count:
            defect+=1
            if h<=55 and lam<=8:
                print('lost',lam,h,g,'formal',len(formal),'strict loss',count,'extra loss',relaxed,flush=True)
        formal=pre(T-g,formal,False)
        extra=[x for x in pre(T-g,real,False) if 0 < x <= T-g-1]
        real=pre(T-g,real,True)
    return gmax+1,defect,rows


def finite_cutoff():
    checked=0
    for h in range(4,48):
        table=carry(h)
        for lam in range(1,1+(h-1)//2):
            T=(lam<<h)-h
            gaps=[T+2-lam*(2*x+1)+a for a,x in table.items()]
            got=sorted(w.bit_length()-1 for w in gaps if w&(w-1)==0)
            assert got==powers(lam,h),(lam,h,got)
            checked+=1
    print('classification through h=47',checked,flush=True)


if __name__=='__main__':
    finite_cutoff()
    totals=Counter()
    for h in range(4,129):
        table=carry(h)
        for lam in (1,2,3,4,5,6,7,8,9,11,15,16,19,23,27,31):
            n,m,p=check(lam,h,table,h<=10 and lam<=7)
            totals.update(dict(families=1,checks=n,losses=m,starts=p))
    print(totals,flush=True)
