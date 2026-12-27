"""Compare all common cut positions and all marks across three full replays."""
from pathlib import Path
base=Path(__file__).resolve().parent
start=353617531486
stop=2071605984630
def lines(name):
    for line in (base/name).read_text(encoding='ascii').splitlines():
        if line:yield line.split()

def main():
    signed={}
    truth={}
    absolute={}
    marks={}
    m=start
    sign=-1
    for u,v,w,x in lines(f'replay_signs_{start}_{stop}.tsv'):
        u,v,w,x=map(int,(u,v,w,x))
        assert u==m and v>u and sign*w==2*x-v-2
        m=v
        sign=1 if 2*x>v+2 else -1
        assert w and 1<=x<=v
        signed[v]=x
    assert m==stop
    m=start
    for v,kind,x in lines('canonical_after_M.tsv'):
        v,x=int(v),int(x)
        assert m<v<=stop and not (v|x)&1 and 2<=x<v
        if kind!='-':
            assert kind in ('V','Z') and x==2
            marks[v]=kind
        else:assert x>2
        truth[v]=v if kind=='Z' else x
        m=v
    assert m==stop
    for row in lines('absolute_center37.tsv'):
        if len(row)!=2:continue
        v,y=map(int,row)
        if start<v<=stop:absolute[v]=y
    assert absolute.keys()==signed.keys() and signed.keys()<=truth.keys()
    for v,x in signed.items():
        assert truth[v]==x
        assert absolute[v]==abs(2*x-v-2)>0
    assert {v:'V' if z==2 else 'Z' for v,z in signed.items() if z in (2,v)}==marks
    print('span',start,stop,'length',stop-start)
    print('scalar cuts incl marks',len(truth),'signed and absolute cuts',len(signed))
    print('marks',sorted(marks.items()))
    print('all common cuts and all marks agree')
if __name__=='__main__':main()
