"""Continue the oriented path with restartable exact even-layer checkpoints."""
from route import here,compile_local,configure,trace

def records(path):
    for line in path.read_text(encoding='utf-8-sig').splitlines():
        if not line or not line[0].isdigit():
            continue
        m,label,r=line.split()
        yield int(m),label,int(r)

def main():
    checkpoints=here/'canonical_continuation.tsv'
    s,e,r=list(records(here/'canonical.log'))[-1]
    assert (s,e,r)==(212089391808,'U',2)
    stop=353617531486
    if checkpoints.exists():
        for m,kind,v in records(checkpoints):
            assert s<m<=stop and m%2==0 and 0<v<m and v%2==0
            assert kind in ('-','U','V','Z') and (kind=='-')==(v!=2)
            s,r=m,v
    print('resume',s,r,'stop',stop,flush=True)
    with compile_local('route') as lib, checkpoints.open('a',encoding='ascii',newline='\n') as f:
        configure(lib)
        while s<stop:
            end=min(stop,s+2**31)
            for m,kind,v in trace(lib,s,end,r//2):
                print(m,kind,v,file=f,sep='\t',flush=True)
                if kind!='-' or m==stop: print(m,kind,v,flush=True)
                s,r=m,v
            assert s==end
    print('COMPLETE',s,r,flush=True)

if __name__=='__main__':
    main()
