"""Check exact finite identities behind adaptive colors. Powers of two only."""
from collections import Counter,defaultdict
from check_colored_words import F

def classes(s,h):
    q=1<<h
    a=defaultdict(list)
    for x in range(q): a[F(s,x)%q].append(x)
    return a

def checks():
    phases=trees=both=shifts=0
    for h in range(5,10):
        m=h//2
        g=h-m
        M=1<<m
        Q=1<<h
        L=1<<g
        for s in range(Q):
            phases+=1
            low=classes(s,m)
            high=classes(s-m,g)
            full=classes(s,h)
            for v0,words in low.items():
                trees+=1
                act=Counter()
                old=set()
                for u in words:
                    old.add((F(s,u)>>m)&1)
                for q in range(L):
                    v=v0+M*q
                    real=Counter(x%M for x in full.get(v,[]))
                    colors=set()
                    for u in words:
                        w=(v-F(s,u))//M%L
                        assert real[u]==len(high.get(w,[]))
                        if real[u]:
                            colors.add((F(s,u)>>m)&1)
                            act[u]+=1
                    if (s-m)%2==0:
                        assert not colors or colors=={q&1}
                if (s-m)%2==0 and len(old)==2: both+=1
                assert all(act[u]==len(high) for u in words)
            for c in (1,3,5):
                def n(t):
                    return ((t-h+c+L-1)//L)%M
                for a in (1,2,3,4):
                    nu=(a&-a).bit_length()-1
                    for j in (m,m+1):
                        if g<j-m+nu+1: continue
                        for i in range(m-nu):
                            s1=(s+(1<<(h-i-nu-1)))%Q
                            assert (s1-s)%(1<<(j-i))==0
                            assert ((a*(n(s1)-n(s))<<i)%M)==M//2
                            shifts+=1
    print('complete phases',phases,'low classes',trees,'two old colors but never jointly active',both,'exact sign reversals',shifts)

if __name__=='__main__': checks()
