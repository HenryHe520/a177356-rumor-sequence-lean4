"""First zeros before S for every unit start in [T-124,T]."""
from weight_image38 import here, T, S, units, table
from ordinary_image38 import compile_local, engine, np, PAUSE
from time import monotonic


def run(f):
    starts=units(S)
    cases={j:x for j,(x,y) in starts.items() if not y}
    assert len(cases)==16 and all(j>=0 for j in cases)
    roots=list(cases.values())
    js=list(cases)
    sref=table("unit38",S,T)
    a=np.asarray([2*(2*x%(T+1))%(T+2)//2 for x in roots],dtype=np.int64)
    hits={}
    print("cases",js,"start",T+2,"end",S,flush=True)
    zero=[j for j,v in zip(js,a) if not v]
    for j in zero:hits[j]=(T+2,cases[j],2*cases[j]%(T+1))
    t=monotonic()
    def jump(m,a,b):
        if PAUSE.exists():raise InterruptedError()
        z=a.copy()
        f(m//2,len(z),(b-m)//2,z.ctypes.data)
        change=np.flatnonzero((a!=0)&(z==0))
        if len(change):
            if b==m+2:
                for i in change:
                    x=int(a[i])*2
                    y=2*x%(b-1)
                    assert 2*y==b and js[i] not in hits
                    hits[js[i]]=(b,x,y)
                    print("hit",js[i],b,x,y,flush=True)
            else:
                h=m+2*((b-m)//4)
                mid=jump(m,a,h)
                assert np.array_equal(jump(h,mid,b),z)
        return z
    m=T+2
    while m<S and np.any(a):
        h=min(S,m+(1<<26))
        a=jump(m,a,h)
        m=h
    assert len(hits)==len(cases)
    with (here/"unit_early38.tsv").open("w",encoding="ascii",newline="\n") as fp:
        print("offset\tn\tT_value\tD\ta_n\tvalue_D-2\tvalue_D-1",file=fp)
        for j in sorted(cases):
            n=T-j
            hit,x,y=hits[j]
            r=cases[j]
            if r in sref:assert sref[r]==(0,hit)
            print(j,n,r,hit,hit-n,x,y,sep="\t",file=fp)
    print("verified",len(hits),"signed overlaps",sum(r in sref for r in roots),
          "seconds",round(monotonic()-t,2))


if __name__=="__main__":
    with compile_local("ordinary_jump38",("-march=native",)) as lib:
        try:run(engine(lib))
        except InterruptedError:print("stopped by flag",flush=True)
