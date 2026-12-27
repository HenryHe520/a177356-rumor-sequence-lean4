"""Simultaneously prescribe the last two greedy words of translations of a grid."""
from itertools import product
from pathlib import Path
from check_prescribed_endings import back
from check_opposite_grids import reset, evolve

def residue(a):
    h=len(a)
    assert h>=2 and a[-1]
    P=1<<h
    A=sum(d<<j for j,d in enumerate(reversed(a)))
    C=sum(j*(d<<j) for j,d in enumerate(reversed(a)))
    if a[-1]==2 and a[-2]==1:
        assert A%4==0 and C%4==2
        return None
    g=a[-1]
    Q=P//g
    assert A%g==C%g==0 and (A//g)%2
    r=C//g*pow(A//g,-1,Q)%Q
    assert r%2==0 and (A-P)//g%2
    return r,Q,A,C

def audit():
    all_tests=tot=0
    for h in range(2,7):
        for w in product(range(3),repeat=h-1):
            a=w+(2,)
            sol=residue(a)
            if sol is None:continue
            r,Q,A,C=sol
            for k in range(1,7):
                q=1<<k
                pre=1<<(k+h+2)
                nsolve=0
                for j in range(q):
                    m=pre+Q*j+r
                    n=m-h
                    z=(m*A-C)//(2*Q)-n-2
                    assert sum((m-p)*(b-1)*(1<<(p-1)) for p,b in enumerate(a[-2::-1],1))-1==Q*z
                    x=[(n*u-sum(l*(u&(1<<l)) for l in range(k)))%q for u in range(q)]
                    freq=[0]*q
                    for y in x:freq[y]+=1
                    nsolve+=sum(freq[(y-z)%q] for y in x)
                assert nsolve==q*q
                tot+=nsolve
                all_tests+=1
    print("two final ones, complete periods",all_tests,"solutions",tot,flush=True)

def reset_pair(t,pattern):
    q=len(pattern)
    init=reset(t+q)
    s=t+q+len(init)
    second=reset(s)
    v=s+len(second)
    plus=pattern+init+[1-d for d in second]
    minus=[1-d for d in plus]
    a=evolve(s,0,plus[q+len(init):])
    for r in range(t+2):
        assert evolve(t,r,plus)==a
        assert evolve(t,r,minus)==0
    return s,v,int(''.join(map(str,plus)),2),a

def check(i,X,m,bits):
    h=len(bits)
    for j in range(i+1,m+1):
        d=j<<(m-j)
        b=int(X>=d)
        X-=d*b
        if j>m-h:assert b==bits[j-m+h-1]
    assert X==0

def example(v,a,bits,sol):
    r,Q,A,C=sol
    U,V=bits
    h=len(U)
    low=max(512,v+v.bit_length()+5)+96+h
    for m in range(low+(r-low)%Q,low+64*Q,Q):
        n=m-h
        u=n-96
        y=a+1
        for i in range(v+1,u+1):
            y=2*y-i*int(2*y>i)
        target=(m*A-C)>>h
        rows,_=back(u,n,target,4)
        if rows[0][y]<0:continue
        turn=0
        F=0
        for i,batch in enumerate(rows,start=u+1):
            d=int(batch[y])
            assert d>=0
            y=2*y-i*d
            if d==2 or d==1 and turn%2:F+=i<<(m-i)
            turn+=d==1
        assert y==target and F>0
        F+=sum(i<<(m-i) for i,b in enumerate(V,n+1) if b)
        assert 0<F<(1<<(m-v))
        check(v,F,m,V)
        check(v,((a+1)<<(m-v))-F,m,U)
        return m,F
    raise ArithmeticError("test range exhausted")

def test(t,h,pattern):
    s,v,P,a=reset_pair(t,pattern)
    words=list(product(range(2),repeat=h))
    ok=bad=grids=ordinary=0
    result=[]
    for U,V in product(words,repeat=2):
        if Path(__file__).with_name("pause_replay.flag").is_file():raise InterruptedError()
        if not (U[-1] or V[-1]):continue
        pair=tuple(x+y for x,y in zip(U,V))
        sol=residue(pair)
        if sol is None:
            bad+=1
            continue
        m,F=example(v,a,(U,V),sol)
        E=((P+1)<<(m-v))-F
        assert 0<E<(1<<(m-t)) and E>>(m-v)==P
        for r in range(t+2):
            check(t,(r<<(m-t))+E,m,U)
            check(t,((r+1)<<(m-t))-E,m,V)
        if t<=9:
            for r in range(1<<(t+1)):
                check(0,(r<<(m-t))+E,m,U)
                check(0,((r+1)<<(m-t))-E,m,V)
            grids+=1<<(t+2)
        if not sum(V):
            assert E%(1<<h)==0
            ordinary+=1
        result.append((t,''.join(map(str,U)),''.join(map(str,V)),m,E))
        ok+=1
    assert ok==5*(4**h)//8 and bad==4**h//8
    print("t",t,"h",h,"s",s,"v",v,"a",a,"ok",ok,"obstruction",bad,
          "m range",min(r[3] for r in result),max(r[3] for r in result),
          "ordinary",ordinary,"full-grid inputs",grids,flush=True)
    return result

def main():
    audit()
    cases=[]
    for t,h in [(4,4),(9,3),(24,4),(96,3)]:
        cases+=test(t,h,[1,0,1,1])
    with Path(__file__).with_name("grid_endings.tsv").open("w",encoding="ascii",newline="\n") as f:
        print("t","plus","minus","m","2^m*x",sep="\t",file=f)
        for row in cases:print(*row,sep="\t",file=f)
    print("ok",len(cases))
if __name__=="__main__":main()
