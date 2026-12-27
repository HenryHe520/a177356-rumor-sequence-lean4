"""Directly count support and index sums on the 37-bit and unit paths."""
from route import here,compile_local
from concurrent.futures import ThreadPoolExecutor
from random import Random
from time import monotonic
import argparse,ctypes as ct
I=ct.c_int64
A=I*60
T=(1<<37)-20
C=212089391806
S=311022909472
J=9242825947646
flag=here/'pause_replay.flag'
dst=here/'word_stats37.tsv'
mask=(1<<64)-1

def cuts(which,end):
    if which==8:
        ls=[(T,T+2-16)]
        file=here/'absolute_center37.tsv'
    elif which==1:
        ls=[(0,0)]
        file=here/'one_to_sync.tsv'
    elif which==32:
        ls=[]
        for l in (here/'product37_units.log').read_text().splitlines():
            if not l.startswith(('checkpoint ','initial ','final ','end ')):continue
            s=int(l.split()[1])
            v=int(l.split('[')[1].split(']')[0].split(',')[5])
            ls.append((s,abs(2*v-s-2)))
        assert ls[0]==(T,T+2-64) and ls[-1]==(C,132005162800)
        return ls
    for row in file.read_text(encoding='ascii').splitlines():
        t,w=map(int,row.split())
        if t<=end:ls.append((t,w))
    assert ls[-1][0]==end and all((t|w)%2==0 for t,w in ls)
    return ls

def work(f,rows):
    state=A()
    moment=[0]*12
    for j,(_,s,y,t,z) in enumerate(rows):
        state[j]=s
        state[j+12]=y
        assert (t-s)%2==0 and s<t
    rems=sorted(set(t-s for _,s,y,t,z in rows))
    out=[]
    off=0
    for stop in rems:
        while off<stop:
            if flag.exists():return []
            step=min(stop-off,1<<27)
            prev=state[:]
            f(step,state)
            for j,(which,s,y,t,z) in enumerate(rows):
                if off>=t-s:continue
                dc=state[j+24]+state[j+36]-prev[j+24]-prev[j+36]
                ds=(state[j+48]-prev[j+48]-prev[j]*dc)&mask
                assert 0<=dc<=step and dc<=ds<=step*dc
                moment[j]+=ds+prev[j]*dc
            off+=step
        for j,(which,s,y,t,z) in enumerate(rows):
            if off!=t-s:continue
            end=state[j+12]
            assert state[j]==t and abs(end)==z
            out.append((which,s,y,t,end,state[j+24],state[j+36],moment[j]))
    return sorted(out)

def test(f):
    rng=Random(218)
    for ix in range(100):
        a=A()
        steps=2*rng.randint(1,700)
        expect=[]
        for j in range(12):
            t=2*rng.choice([0,1,rng.randint(1,200),rng.randint(1,1<<48)])
            r=rng.randint(1,t+1)
            a[j],a[j+12]=t,2*r-t-2
            a[j+48]=rng.randrange(1<<63)
            total=a[j+48]
            odd=even=0
            for i in range(t+1,t+steps+1):
                b=int(2*r>i)
                r=2*r-b*i
                assert 1<=r<=i+1
                if i%2:odd+=b
                else:even+=b
                total+=i*b
            expect.append((t+steps,2*r-(t+steps)-2,odd,even,total&mask))
        f(steps,a)
        for j,x in enumerate(expect):
            assert (a[j],a[j+12],a[j+24],a[j+36],a[j+48]&mask)==x
    print('scalar comparisons',12*(ix+1),flush=True)

def main(f,threads,end):
    seen={}
    if dst.exists():
        for row in dst.read_text(encoding='ascii').splitlines():
            which,s,y,t,v,o,e,total=map(int,row.split())
            seen[which,s,y,t,abs(v)]=(v,o,e,total)
    since=monotonic()
    with dst.open('a',encoding='ascii',newline='\n') as out:
        for which,stop in [(32,C),(8,end),(1,S)]:
            data=cuts(which,stop)
            records=[(which,s,y,t,z) for (s,y),(t,z) in zip(data,data[1:])]
            todo=[a for a in records if a not in seen]
            if which==1:todo.sort(key=lambda a:a[3]-a[1],reverse=True)
            jobs=[todo[i:i+12] for i in range(0,len(todo),12)]
            print('seed',which,'cuts',len(todo),'jobs',len(jobs),flush=True)
            with ThreadPoolExecutor(max_workers=threads) as pool:
                for i,batch in enumerate(pool.map(lambda chunk:work(f,chunk),jobs)):
                    if not batch:
                        print('paused',flush=True)
                        return
                    for u,s,y,t,v,o,e,total in batch:
                        print(u,s,y,t,v,o,e,total,sep='\t',file=out,flush=True)
                        seen[u,s,y,t,abs(v)]=(v,o,e,total)
                    if not i%4 or i+1==len(jobs):
                        print('batch',i+1,'seconds',round(monotonic()-since,2),flush=True)
            assert all(x in seen for x in records)
            print('complete',which,'through',stop,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--threads',type=int,default=5)
    p.add_argument('--end',type=int,default=J)
    p.add_argument('--test',action='store_true')
    args=p.parse_args()
    with compile_local('word_stats37',('-march=native','-fwrapv')) as lib:
        f=lib.word_stats
        f.restype=None
        f.argtypes=[I,ct.POINTER(I)]
        test(f)
        cuts(32,C)
        cuts(8,args.end)
        if not args.test:
            main(f,args.threads,args.end)
