"""Sharp mirror windows. Local congruences, dyadic pullback and direct remainders."""
from random import Random
from pathlib import Path
import numpy as np


def W(x):
    ans = 0
    while x:
        y = x & -x
        ans += (y.bit_length()-1)*y
        x -= y
    return ans


def residue(k,left,L,i,x,y):
    N = 1<<L
    return (W(x)-(i*k+L-left)*x-y-1)%N+1


def allowed(k,left,L,i,x,y):
    return residue(k,left,L,i,x,y) <= i*k+L-left+2


def pull(k,left,L,words):
    r = len(words)-1
    D = ((r+3)*k-1).bit_length()+6
    target,d = words[-1],L
    for i in reversed(range(r)):
        x = words[i]
        a = residue(k,left,L,i,x,words[i+1])
        lam = i*k-left
        assert a <= lam+L+2
        p = d+D
        lift = (((lam+L)*x-W(x)+a+words[i+1])>>L)
        goal = (lift<<p)-((2*target+1)<<(D-1))
        def edges(v,j):
            start = ((lam+j)*v-W(v))<<(p-j)
            return start,start+((lam+j+2)<<(p-j))-2
        lo,hi = edges(x,L)
        assert lo<=goal<=hi
        for j in range(L+1,p+1):
            x *= 2
            lo,hi = edges(x,j)
            if hi<goal:
                x += 1
                lo,hi = edges(x,j)
            assert lo<=goal<=hi
        assert max(hi-goal,goal-lo)+2 < 1<<(D-1)
        target,d = x,p
    return target,d


def play(k,left,L,z,r):
    s = (1<<k)-left
    words = [0]*(r+1)
    m = z
    for t in range(r*k+L):
        bit,z = divmod(2*z,s+1+t)
        m = min(z,m)
        i,j = divmod(t,k)
        if j<L:
            words[i] = 2*words[i]+bit
    return words,m


def witness(k,left,L,words):
    a,d = pull(k,left,L,words)
    s = (1<<k)-left
    z = ((2*a+1)*s)>>(d+1)
    assert z - ((a*s)>>d) > 20
    for j in range(12):
        w,m = play(k,left,L,z+j,len(words)-1)
        if m>2:
            assert w==words
            return z+j,m
    raise AssertionError("too many early hits")


def mirror(k,h):
    x = (3<<(h-1))-1
    y = (1<<(2*h))-1-x
    assert int(format(y,"0"+str(2*h)+"b")[::-1],2)==x
    assert residue(k,h,2*h,0,x,y)==h+2
    assert residue(k,h,2*h,1,y,x)==1+((3*k<<(h-1))%(1<<(2*h)))
    return [x,y,x]


def direct(k,left,L):
    N = 1<<L
    valid = {x*N*N+y*N+z for x in range(N) for y in range(N)
             if allowed(k,left,L,0,x,y) for z in range(N) if allowed(k,left,L,1,y,z)}
    t = (1<<k)-left
    z = np.arange(3,t,dtype=np.int64)
    ok = np.ones_like(z,dtype=bool)
    code = np.zeros_like(z)
    for j in range(2*k+L):
        bit,z = np.divmod(2*z,t+1+j)
        ok &= z>2
        if j%k<L:
            code = 2*code+bit
    reached = set(map(int,np.unique(code[ok])))
    assert reached<=valid
    print("direct",k,left,L,len(valid),len(reached),len(z),flush=True)
    return len(valid)==len(reached)


def main():
    rng = Random(1875)
    lines = ["k\tleft\tlength\tfirst\tsecond\tthird\troot_hex\tmin_residue_hex"]
    for k in [64,65,127,128,200,256,512,1024,2048]:
        n = k.bit_length()-1
        for h in sorted({n//2,(k&-k).bit_length()-2}):
            if h<1:
                continue
            x,y,z = w = mirror(k,h)
            root,m = witness(k,h,2*h,w)
            lines.append("\t".join(map(str,(k,h,2*h,x,y,z,hex(root),hex(m)))))
    Path("reflected_witnesses.tsv").write_text("\n".join(lines)+"\n",encoding="ascii")
    print("mirrored true positive witnesses",len(lines)-1,lines[1],flush=True)
    cases = 0
    for k in [128,173,256,512]:
        for r in [2,3,4]:
            for L in [2,5,13,k//3]:
                for left in sorted({0,L//2,L}):
                    words = [rng.randrange(1<<L)]
                    for i in range(r):
                        x = words[-1]
                        a = rng.randint(1,i*k+L-left+2)
                        words.append((W(x)-(i*k+L-left)*x-a)%(1<<L))
                    witness(k,left,L,words)
                    cases += 1
    print("other constructive pulls",cases,flush=True)
    for a,b,c in [(1500,5,50),(400,5,130)]:
        assert pow(a,100*b*a)<pow(a-1,100*b*(a-1))*(1<<(c*a//10))
    print("both entropy bounds checked",flush=True)
    print("direct k left length allowed reached roots")
    for k,left,L in [(13,2,4),(16,1,4),(18,2,4),(19,0,4),(19,2,4),(19,4,4),(19,2,5),(20,3,6)]:
        assert direct(k,left,L)


if __name__=="__main__":
    main()
