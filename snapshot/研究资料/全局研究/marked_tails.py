"""A directed replay from each distinct first marked return layer."""
from functools import lru_cache
from pathlib import Path
from collections import Counter
import sys
from route import compile_local,configure,trace


def main():
    odd='--all-odd' in sys.argv[1:]
    path=Path('odd_27.log' if odd else 'cohort_27.log')
    data=path.read_text(encoding='utf-16' if path.read_bytes()[:2]==b'\xff\xfe' else 'utf-8-sig')
    marks=[tuple(map(int,line.split()[1:])) for line in data.splitlines() if line.startswith('marked ')]
    assert len({m for m,n,s in marks})==len(marks)
    if not odd: assert len(marks)==34
    records=Counter()
    deaths=Counter()
    with compile_local('route') as lib:
        configure(lib)
        @lru_cache(maxsize=None)
        def future(t):
            m,label,r=next(trace(lib,t+1,2**31))
            assert label in ('U','V','Z') and r==2
            if label=='Z':
                return ((m,label),)
            return ((m-1 if label=='U' else m,label),)+future(m-1)
        print('odd-return count example original-path tail-to-death',flush=True)
        for t,n,s in marks:
            assert t%16 in (11,15)
            assert 3<=s<t and s%2==1
            word=[]
            for m,k,r in trace(lib,s+1,t+1):
                assert k in ('U','V')
                word.append((m-1 if k=='U' else m,k))
            assert word[-1]==(t,'U')
            first=''.join(w for _,w in word).split('U')
            assert len(first[-2])>=2 and all(len(x)<=1 for x in first[:-2])
            f=future(t)
            code=''.join(k for m,k in f)
            assert code[-1]=='Z'
            segments=code[:-1].split('U')
            assert all(len(chunk)<2 for chunk in segments[:-1])
            records[min(2,len(segments[-1]))]+=n
            deaths[f[-1][0]]+=n
            def dates(seq):
                return ','.join(f'{m}{k}' for m,k in seq)
            print(t,n,s,dates(word),dates(f),flush=True)
    print('final pending mirrors',sorted(records.items()))
    print('deaths and counts',sorted(deaths.items()))
    if not odd:
        assert [records[i] for i in range(3)]==[314592,1410724,23]
    else:
        last=[line for line in data.splitlines() if line.startswith('at ')][-1].split()
        assert int(last[5])==0
        assert [records[i] for i in range(3)]==list(map(int,last[30:33]))
    print('first marked return layers',len(marks),'total',sum(records.values()))
    print('OK')

if __name__=='__main__':
    main()
