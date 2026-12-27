"""The tree which retains both children only when the unreduced value equals i."""
from collections import Counter,defaultdict
from math import sqrt

def children(i,v,e):
    a=2*v+e
    if a==i:return (0,i)
    return ((a-i if a>i else a),)

def advance(row,i,e):
    ans=Counter()
    for v,r in row.items():
        for w in children(i,v,e):ans[w]+=r
    return ans

def cdf(i,t):
    return [sum(t[z] for e in (0,1) for z in children(i,v,e)) for v in range(i)]

def exact():
    widths={0:1}
    data=[{0:0}]
    total=ev=0
    for i in range(1,15):
        # Map of (input word, quotient word) to the terminal coordinate.
        data1=[{} for j in range(1<<i)]
        for E,row in enumerate(data):
            for P,v in row.items():
                for e in (0,1):
                    for z in children(i,v,e):
                        b=(2*v+e-z)//i
                        assert 0<=z<=i and b in (0,1)
                        assert 2*P+b not in data1[2*E+e]
                        data1[2*E+e][2*P+b]=z
                        total+=1
        data=data1
        W={}
        for p,r in widths.items():
            W[2*p]=min(i+1,2*r)
            if 2*r>i: W[2*p+1]=2*r-i
        widths=W
        inspect=defaultdict(list)
        for E,row in enumerate(data):
            for p,z in row.items():
                val=sum((i-j)*(1<<j) for j in range(i) if p>>j&1)
                assert val+z==E
                inspect[p].append(z)
        assert all(l==list(range(widths[p])) for p,l in inspect.items())
        assert widths.keys()==inspect.keys()
        assert sum(widths.values())==sum(map(len,data))
        for t in range(2,i+1):
            for r in range(1,t):
                v=r
                a=0
                for j in range(t+1,i+1):
                    a+=2*v==j
                    v=2*v-j*(2*v>j)
                real=Counter(data[r<<(i-t)].values())
                assert real==Counter({0:a,v:1})
                ev+=1
    print('actual paths',total,'dyadic pairs',ev)

def moments():
    for m in [16,32,64,128,256,512,1024,2048,4096]:
        T=[1]*(m+1)
        gap=10
        obs=0
        err=0
        for i in range(m,0,-1):
            s=cdf(i,T)
            assert sum(s)==2*sum(T)-T[-1]
            n=i-1
            if n>=16 and 3*n.bit_length()<=m-n:
                mn=min(s)/s[0]
                mx=max(s)/s[0]
                err=max(err,mx-1.5,1-mn)
                for v in range(1,n+1):
                    assert (4*s[v]+s[0])//(4*s[0])==1
                    obs+=1
                gap=min(gap,1.75-mx,mn-0.75)
            T=s
        C=(T[0]/(1<<m))/sqrt(m)
        print('m C_m floor-test-cells margin excess',m,round(C,9),obs,round(gap,7),round(err,7),flush=True)

if __name__=='__main__':
    exact()
    moments()
    print('OK')
