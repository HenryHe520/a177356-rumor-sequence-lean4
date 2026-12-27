"""Independent small runs, histogram consistency, and actual paths at cutoffs."""
from collections import Counter
from pathlib import Path
import ctypes as ct

from cohort import census
from route import U,compile_local


def small(end,block,odd=False):
    layers=range(3,end,2) if odd else [s for s in range(16,end) if s%16 in (11,15)]
    alive=Counter()
    dead=Counter()
    targets=Counter()
    for s in layers:
        r=1
        pending=completed=0
        for n in range(s+1,end+1):
            prev=r
            r=2*r%n
            if not r:
                dead[3*completed+min(2,pending)]+=1
                break
            if r==2 and prev!=1:
                pending+=1
            if r==1:
                if pending>=2:
                    targets[n]+=1
                    completed+=1
                pending=0
        if r:
            alive[r,3*completed+min(2,pending)]+=1
    for info,states,totals,marked,_ in census(end,[end],block,odd):
        computed=Counter({(r,k):c for r,counts,_ in states for k,c in enumerate(counts) if c})
        assert alive==computed
        assert [dead[k] for k in range(6)]==list(info.dead)
        assert marked==targets
    print('naive',end,'all odd',odd,'pair batch',block,'seeds',len(layers),'live',alive.total(),'dead',dead.total())


def read_table(path):
    data={}
    for line in Path(path).read_text().splitlines()[1:]:
        r,*values=map(int,line.split())
        assert len(values)==12 and r not in data
        data[r]=values
    return data


def summary():
    lines=Path('cohort_27.log').read_text(encoding='utf-16' if
        Path('cohort_27.log').read_bytes()[:2]==b'\xff\xfe' else 'utf-8-sig').splitlines()
    marked=Counter()
    rows=0
    for line in lines:
        a=line.split()
        if a[0]=='marked':
            t,n,s=map(int,a[1:])
            assert t not in marked and 16<s<t and s%16 in (11,15)
            marked[t]=n
        elif a[0]=='at':
            ind=a.index('type')
            live=[int(x) for x in a[ind+1:ind+7]]
            dead=[int(x) for x in a[ind+10:ind+16]]
            assert sum(live)==int(a[5]) and sum(dead)==int(a[9])
            assert sum(live)+sum(dead)==int(a[3])
            assert sum(live[3:])+sum(dead[3:])==marked.total()==int(a[14])
            m=int(a[1])
            if m in (2**27,2**28,2**29,2**30):
                table=read_table('cohort_27_'+('cut' if m==2**27 else str(m))+'.txt')
                assert len(table)==int(a[7])
                assert [sum(row[i] for row in table.values()) for i in range(6)]==live
            rows+=1
    assert marked.total()==1725339 and len(marked)==34
    assert marked.most_common(4)==[(227462111,698006),(302467995,590192),(86394911,314430),(5494683,120121)]
    assert dead==[3821528,11183084,47263,314592,1410724,23]
    print('aggregate rows',rows,'distinct marked layers',len(marked),'marked starts',marked.total())
    print('four largest layers',marked.most_common(4))


def replay():
    # Every individual event obtained using a simple, single physical step
    # recurrence, stopping permanently at a true zero.
    with compile_local('route_verify') as lib:
        lib.full_step.argtypes=[U,U,U,ct.POINTER(U)]
        lib.full_step.restype=U
        def path(m,r,limit):
            info=(U*2)()
            event=[]
            while r and m<limit:
                m=lib.full_step(m,r,limit,info)
                prev,r=info
                if r==0: event.append((m,'Z'))
                if r==2: event.append((m-1,'U') if prev==1 else (m,'V'))
            return event,m,r
        for seed in [6267,202751,461995]:
            events,m,r=path(seed+1,2,4000000)
            assert not r
            code=''.join(k for t,k in events)
            assert code.count('Z')==1
            chunks=code[:-1].split('U')
            assert chunks[-1].count('V')>=2 and sum(len(c)>=2 for c in chunks[:-1])==1
            print('unfinished second segment',seed,events)
        for r,fields in read_table('cohort_27_536870912.txt').items():
            events,m,z=path(2**29,r,2**31)
            assert not z
            if r==317170336: assert events==[(753950542,'Z')]
            else: assert events==[(753950542,'V'),(1449322158,'Z')]
            print('from',2**29,r,'starts',sum(fields[:6]),'events',events)


if __name__=='__main__':
    for end,block in [(2048,1),(4096,17),(8192,64),(16384,103)]:
        small(end,block)
    summary()
    replay()
    print('OK')
