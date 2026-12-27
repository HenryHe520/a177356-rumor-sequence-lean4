"""Exact integer checks for round 40, standard library only."""
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
M0 = 2048*122
def S(c):
    return sum(i*(c & (1<<i)) for i in range(c.bit_length()))

def box(q,x):
    a,b = 1024*q-5,256*q-1
    return (x,x+b,x+a,x+a+b)

def back(m,ys,h):
    states = set(ys)
    for j in range(h):
        states = {v//2 for y in states for v in (y,y+m)
                  if v%2==0 and 0<v<2*(m-1)}
        if not states:
            break
        m -= 1
    return states

def forward(m,x,h):
    word = 0
    for i in range(1,h+1):
        assert 0<x<m+i-1
        e,x = divmod(2*x,m+i)
        word = 2*word+e
    return x,word

def deaths(M,j):
    states = [(0,0)]
    for i in range(j):
        m = M+j-i
        states = [(v//2,c+(b<<i)) for y,c in states
                  for b in (0,1) if (v:=y+b*m)%2==0 and 0<v<2*(m-1)]
    return sorted(states)

bases = defaultdict(list)
for c in range(2048):
    if not c & 1281:
        bases[S(c)%2048].append(c)
single = {s:v[0] for s,v in bases.items() if len(v)==1}
assert Counter(map(len,bases.values()))=={1:164,2:46}
assert min(single.values())==4 and max(single.values())==762
def counts(h):
    mod = 1<<h
    hist = Counter((11*p+S(p))%mod for p in range(mod))
    return [sum(hist[y%mod] for y in box(122,x)) for x in range(mod)]

def shape():
    H = {h:counts(h) for h in range(5,9)}
    B = [i for i,v in enumerate(H[6]) if not v]
    assert B==[10,15,22,27,34,39,46,51] and H[7]==2*H[6]
    print("B-B",sorted({(i-j)%64 for i in B for j in B}))
    P=defaultdict(list)
    for p in range(32):
        w=11*p+S(p)
        P[w%32].append((p,w//32))
    odd=[]
    for r in range(32):
        assert len(P[r])==(2 if r%4 in (0,3) else 0)
        if not P[r]:
            continue
        (a,b),(c,d)=P[r]
        assert (c-a,d-b) in [(24,11),(8,4)]
        if d-b==11:
            odd.append(r)
    print('odd pairs',odd)
    for x in range(64):
        assert H[5][x%32]==(6 if x%4<2 else 2)
        if x%4<2:
            assert any(y%32 in odd for y in box(122,x))
        shared=[(i,j) for i,y in enumerate(box(122,x))
                for j,z in enumerate(box(122,x+122)) if y%32==z%32 and P[y%32]]
        assert shared==([(3,0)] if x%4 in (1,2) else [])
    for h,v in H.items():
        total=[a+v[(x+122)%len(v)] for x,a in enumerate(v)]
        print('depth',h,sorted(Counter(total).items()))
    fail=[sum(v[x]+v[(x+q)%256]==0 for x in range(256)) for q in range(256)]
    assert min(fail)==2 and fail[122]==26 and v[21]==v[143]==0
    print('min eighth-step misses',min(fail),'at shifts',[q for q,n in enumerate(fail) if n==2])
    groups=defaultdict(set)
    for y in range(1,M0-11):
        r=y
        for m in range(M0-10,M0+1):
            r=2*r%m
        if r:
            groups[r].add(y)
    num=0
    for r,ys in groups.items():
        if len(ys)!=8:
            continue
        c=single[r%2048]
        x=122*c+(r-S(c))//2048
        assert ys==set(box(122,x)+box(122,x+122))
        for z in (x,x+122):
            for h in range(5,8):
                assert len(back(M0-11,box(122,z),h))==H[h][z%(1<<h)]
        num+=1
    print('q=122 actual eight groups checked',num)
    assert num==164*122-2

def suffixes():
    rows=[]
    for j in range(1,33):
        A=deaths(M0,j)
        # At the second layer every integral suffix with last bit one is legal.
        assert A==[(r-(c<<(45-j)),c) for r,c in deaths(M0+(1<<45),j)]
        for r,c in A:
            assert c%2 and forward(M0,r,j)==(0,c)
            if j<32:
                assert j<=24 and r%2048 not in bases
            rows.append((j,r,c,r%2048,r%8))
        if A:
            print('j',j,'count',len(A),'even',[r for r,c in A if r%2==0])
    with (HERE/'suffixes.tsv').open('w',encoding='utf8') as f:
        print('delay','r0','C','r0_mod_2048','r0_mod_8',sep='\t',file=f)
        for row in rows:
            print(*row,sep='\t',file=f)
    assert len(A)==18 and min(M0+2-r for r,c in A)>2048
    assert all(M0+2-r not in [8,512,2048,4096] for r,c in A)
    valid=[(r,c) for r,c in A if r%8 in (0,2)]
    assert len(valid)==7
    print('compatible suffixes',valid)
    nums=[]
    for k in range(256):
        M=M0+(k<<35)
        hits=[r+8*C*k for r,C in valid if (r+8*C*k)%2048 in single]
        assert all(len(back(M,[r],11))==8 for r in hits)
        nums.append(len(hits))
        if k==0:
            print('k=0 (r, 35-step histories)',[(r,len(back(M,[r],35))) for r in hits])
    print('k mod 256 distribution',sorted(Counter(nums).items()),'sum',sum(nums))
    print('missing k',[i for i,n in enumerate(nums) if not n])
    assert nums.count(0)==9 and sum(nums)==574
    return valid

def words(M,r):
    return {(forward(M-35,v,24)[1], forward(M-35,v,35)[1]%2048)
            for v in back(M,[r],35)}

def witnesses(A):
    mod=1<<24
    num=0
    with (HERE/'witnesses.tsv').open('w',encoding='utf8') as f:
        print('s','c','x_mod_2^24','r0','C','k_mod_2^32','R','J_mod_2^67',
              'left24','right24',sep='\t',file=f)
        for s,c in sorted(single.items()):
            r0,C=next((r,C) for r,C in A if r%8==s%8)
            for z,expected in [(6,(8,0)),(7,(4,20)),(21,(0,0)),(10277,(4,0))]:
                R=s+2048*((z-122*c+S(c)//2048)%mod)
                assert R>0
                k0=((R-r0)//8*pow(C,-1,1<<32))%(1<<32)
                J=(-M0-(k0<<35))%(1<<67)
                assert J>67 and (J+M0+(k0<<35))%(1<<67)==0
                for k in (k0+(1<<32),k0+(2<<32)):
                    q=122+(k<<24)
                    M=2048*q
                    r=r0+8*C*k
                    assert (r-R)%(1<<35)==0 and forward(M,r,32)==(0,C)
                    x=c*q+(r-S(c))//2048
                    assert x%mod==z
                    boxes=[box(q,x),box(q,x+q)]
                    assert set(sum(boxes,()))==back(M,[r],11)
                    assert tuple(len(back(M-11,b,5)) for b in boxes)==(
                        (6,2) if z%4<2 else (2,6))
                    actual=tuple(len(back(M-11,b,24)) for b in boxes)
                    assert actual==expected
                    assert words(M,r)==words(M,R)
                    assert len(back(M,[r],19))>0 or z==21
                    if z==21:
                        assert not back(M,[r],19)
                    for u in back(M,[r],16):
                        assert forward(M-16,u,48)[0]==0
                    num+=1
                print(s,c,z,r0,C,k0,R,J,*expected,sep='\t',file=f)
    print('matched history checks',num)
    # Test quiet suffixes on small layers, without constructing a 2^J-sized integer.
    for j in range(2,101):
        for R in [2,5,98]:
            assert forward((R<<j)-j,R,j)==(0,1)

def deep(A):
    num=0
    for s,c in sorted(single.items()):
        r0,C=next((r,C) for r,C in A if r%8==s%8)
        for corner in range(8):
            u=c+(corner%2)+256*((corner//2)%2)+1024*(corner//4)
            old=None
            for L in (11,16,35,64,128,256):
                # Nested prefixes of an alternating binary pattern.
                U=u+sum(1<<j for j in range(11,L,2))
                mod=1<<(L-3)
                k=(S(U)-M0*U-r0)//8*pow(C+(U<<32),-1,mod)%mod
                if old:
                    assert k%old[0]==old[1]
                old=(mod,k)
                # Represent the large exponent symbolically by its residue J.
                J=(-M0-(k<<35))%(1<<(L+32))
                assert J>L+32 and (J+M0+(k<<35))%(1<<(L+32))==0
                M=M0+((k+mod)<<35)
                r=r0+8*C*(k+mod)
                R=r%(1<<L)
                assert R>0 and M+2-r>=3<<L
                for target in (r,R):
                    v=(target+M*U-S(U))>>L
                    assert forward(M-L,v,L)==(target,U)
                assert forward(M,r,32)==(0,C)
                num+=1
    print("prescribed prefixes through 256 bits checked",num)

if __name__=='__main__':
    shape()
    A=suffixes()
    witnesses(A)
    deep(A)
    print("PASS")

