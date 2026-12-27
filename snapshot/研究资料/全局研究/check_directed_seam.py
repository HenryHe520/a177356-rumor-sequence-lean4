"""Two short finite certificates. Direct prefix enumeration, no state merging."""
from fractions import Fraction as F

W='01011011101111111011110111011' # binary terminating threshold
def allowed(x,bad,minword):
    if x.endswith(bad):return False
    return all(x[-j:]>=minword[:j] for j in range(1,min(len(x),len(minword))+1))

def test(left,right,bad=(),minword=''):
    # entry is E,x,y. lower and upper bounds are inclusive
    states=[(e,'','') for e in range(min(1,2-left),max(1,2-left)+1)]
    counts=[len(states)]
    for i in range(1-left,right+1):
        states=[(t,x+u,y+v)
                for e,x,y in states
                for u in '01' if allowed(x+u,bad,minword)
                for v in '01' if allowed(y+v,bad,minword)
                if min(i+2,1)<=(t:=2*e-i*int(u)-int(v))<=max(1,i+2)]
        counts.append(len(states))
        if not states:break
    print('word',minword,'forbidden',bad,'left',left,'last',i,'counts',counts)
    assert not states

if __name__=='__main__':
    for w,r in [(W,35),('0101101111',19)]:
        c=F(int(w,2),1<<len(w))
        print('threshold',c,float(c))
        test(2,r,minword=w)
    for bound in ('0000','1111'):
        test(7,12,bad=('010','101',bound))
    t=F(10000,15153)
    S=lambda a,b:sum(t**i for i in range(a,b+1))
    assert S(2,4)*S(2,5)<1
    assert 15153**5<8*10000**5
    print('run generating functions',S(2,4)*S(2,5),float(S(2,4)*S(2,5)))
