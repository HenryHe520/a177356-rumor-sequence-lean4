"""Record deadlines and first positive coalescences, with the R37 finite extension."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'R37'))
from survey import scan
from collections import Counter

def compute():
    n=1<<20
    d=scan(n,2*n)
    ext={}
    for line in (here.parent/'R37'/'extension.log').read_text(encoding='utf-8-sig').splitlines():
        p=line.split()
        if p and p[0]=='root':ext[int(p[1])]=int(p[-1])
    best=0
    records=[]
    roots={}
    for u in range(5,n,2):
        r=d[u]
        if not r.end:
            r.end=d[r.parent].end if r.parent else ext[u]
        assert r.end>u and (not r.parent or d[r.parent].end==r.end)
        if r.end>best:
            assert not r.parent and r.end not in roots
            print('record U F M gap',u,best,r.end,r.end-max(u,best))
            records.append((u,best,r.end))
            best=r.end
        roots.setdefault(r.end,u)
    print('records',len(records),'endpoints',len(roots),'best',best)
    cuts=Counter()
    logcut=Counter()
    for u in range(5,n,2):
        h=u.bit_length()-3
        r=d[u]
        if r.at:
            assert r.at>=u and r.at<r.end
            cuts['at_launch' if r.at==u else 'short' if r.at<=u+h else 'later']+=1
        else:
            cuts['representative_at_cutoff']+=1
        if r.at and r.at<=u+h+2:
            logcut['launch' if r.at==u else 'window']+=1
        else:logcut['not_by_log']+=1
    print('short positive mergers at h=floor(log2 U)-2',dict(cuts))
    print('positive mergers at h=floor(log2 U)',dict(logcut))
    for u,f,end in records:
        z=1
        contacts=[]
        for m in range(u+1,f+1):
            q,z=divmod(2*z,m)
            if z==2 and m>u+1:
                r=roots.get(m,0)
                contacts.append((m,'V' if q else 'U',r if 0<r<u else 0))
        print('U',u,'at frontier',z,'twos (M,direction,earliest prior root or zero)',contacts)
    return d,records,roots
if __name__=='__main__':compute()
