"""Check visits, heads, covariances. Unit scale is y=1, B=5."""
from route import compile_local, ct, U

def arithmetic(n,case):
    if case=='power':return (1<<n)-n
    if case=='ratio':return (5<<n)//3+33
    return (1<<n)-(1<<(2*n//3))+(1<<(n//3))+1

def direct(n,S,h):
    b=[0]*5
    for z in range(1,S+1):
        H=V=0
        r=S//n
        for t in range(1,h+1):
            m=S+t
            q,v=divmod(z*2-1,m)
            z=v+1
            w=m+2-z
            H+=int(z<=r if q else w<=r)
            V+=int(min(z,w)<=r)
        a=[H,V,H*H,H*V,V*V]
        for j,x in enumerate(a):b[j]+=x
    return b

def check(lib,width,n,case,limit):
    def integer(v):
        return (U*(width//64)).from_buffer_copy(v.to_bytes(width//8,'little'))
    S=arithmetic(n,case)
    m=(1<<S.bit_length())-1
    h=5*n
    assert S.bit_length()+2<width
    a=(U*5)()
    size=limit or S
    lib.moments(integer(S),integer(m),integer(S//n),h,size,int(limit!=0),2026122401+S%503,a)
    if not limit and n<14:assert list(a)==direct(n,S,h)
    g,v,g2,gv,v2=[x/size for x in a]
    print(n,case,'sample' if limit else 'full',size,*('%.6f'%x for x in (g,v,g2-g*g,gv-g*v,v2-v*v)),flush=True)

if __name__=='__main__':
    print('n case sampling size E(H) E(V) Var(H) Cov(H,V) Var(V)',flush=True)
    for width,nvalues in ((64,((12,0),(18,0),(60,600000))),(128,((120,400000),)),(256,((240,250000),)),(512,((480,120000),))):
        with compile_local('visit_moments',('-DWIDTH='+str(width),)) as lib:
            ptr=ct.POINTER(U)
            lib.moments.argtypes=[ptr,ptr,ptr,ct.c_uint,U,ct.c_int,U,ptr]
            lib.moments.restype=None
            for n,limit in nvalues:
                for case in ('power','ratio','sparse'):
                    check(lib,width,n,case,limit)
    print('limiting model 5 10 5 10 30')
