"""Fractional weights.  Only integer numerators are used."""
from collections import Counter

def prefix_tables():
    tab=[(0,0,0)]
    for j in range(1,15):
        q=1<<j
        new=[]
        for a,b,m in tab:
            for x in [a,a+q//2]:
                for y in [b,b+q//2]:
                    z=2*m+(x+j*y)%q
                    if y%2 and z<q:
                        new.append((x,y,z))
        tab=new
        print(j,len(tab))
        if j>=9:
            expected=set()
            for c,k in [(1,1),(2,1),(3,1),(3,3)]:
                for v in [0,1]:
                    y=k+v*(q//2)
                    x=(-c*k-v*j*(q//2))%q
                    m=q-(j+2-c)*k
                    expected.add((x,y,m))
            assert set(tab)==expected
        if j==9:
            print("j=9",sorted(tab))

def mass(t,k):
    a=k*(t+2)
    j=1
    while k*(t+j)>=1<<j:
        a-=(k*(t+j))>>j
        j+=1
    return a

def main():
    prefix_tables()
    cs=Counter()
    for t in range(1,1025):
        for k in range(1,1024,2):
            a=mass(t,k)
            good=(k==1 and any((t+c).bit_count()==1 for c in [1,2,3]))
            assert (a==2)==good and a>=2
            cs["odd multiplier"]+=1
            if a==2:
                cs["equal"]+=1
            if (t+k)%37==0:
                assert mass(t,k<<5)==mass(t+5,k)
                cs["time shift"]+=1
    print(cs)
    for t in range(1,30):
        for k in range(1,256,2):
            if k*(t+9)<512:
                assert (mass(t,k)==2)==(k==1 and any((t+c).bit_count()==1 for c in [1,2,3]))
    print("finite tests passed")

if __name__=="__main__":
    main()
