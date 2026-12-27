"""Finite checks for two moving windows and truncated signed products."""
from collections import Counter
from math import cos,pi
from functools import lru_cache

@lru_cache(None)
def energy(t,m):
    if t==m:return 1
    h=m-t
    w=[0]
    for i in range(1,h+1):
        w+= [z+((t+i)<<(h-i)) for z in w]
    return sum(r*r for r in Counter(z%(1<<h) for z in w).values())/(1<<h)

def signed(t,m):
    h=m-t
    leaves=[((0,),())]
    for i in range(m,t,-1):
        leaves=[(((ds[0]+i*z)//2,)+ds,(z,)+zs) for ds,zs in leaves for z in (-1,0,1)
                if not (ds[0]+i*z)%2]
    assert sum(2.**(-sum(map(abs,z))) for _,z in leaves)==energy(t,m)
    return leaves

def fourier(t,m):
    h=m-t
    rows=[]
    for x in range(1<<h):
        weights=[]
        us=[0.]
        for j in range(1,h+1):
            u=(((t+j)*x+(1<<(j-1)))%(1<<j))/(1<<j)-.5
            us.append(u)
            weights.append(cos(pi*u)**2 if u!=-.5 else 0.)
        if min(weights)>0:
            e=[int(4*us[j+2]-4*us[j+1]+us[j]) for j in range(h-1)]
            rows.append((x,weights,e))
    assert abs(sum(prod(w) for _,w,_ in rows)-energy(t,m))<1e-8
    return rows

def prod(w):
    a=1.
    for x in w:a*=x
    return a

def truncated(x,xx,h):
    y=z=0
    for k,(a,b) in enumerate(zip(x,xx)):
        y+=sum(x[u]*xx[k-u] for u in range(k+1))<<k
        z+=k*(sum(x[u]*xx[k-u] for u in range(k+1))<<k)
        assert (z-(h-1)*y)%(2<<k)==0

def main():
    c=Counter()
    largest=[0,0]
    for H in range(2,8):
        N=1<<H
        for t in range(N+1,2*N,2):
            for h in range(3,min(N,10)+1,2):
                m=t+h
                v=fourier(t,m)
                a=signed(t,m)
                c['layers']+=1
                assert sum(2.**(-sum(map(abs,z))) for _,z in a if z[-1])==energy(t,m)-energy(t,m-1)
                assert abs(sum(prod(w) for x,w,_ in v if x%2)-energy(t,m)+energy(t+1,m))<1e-8
                for _,z in a:
                    if not z[-1]:continue
                    for x,w,e in v:
                        if x%2:
                            truncated(z[::-1],e,h)
                            c['product pairs']+=1
                            c['congruences']+=h-1
                for l in range(h):
                    for r in range(l+1,h+1):
                        scale=N+(1<<(r-l))
                        c['windows']+=1
                        fr=sum(prod(w[:l])*prod(w[r:]) for _,w,_ in v)
                        sr=sum(2.**(-sum(map(abs,z[:l]+z[r:]))) for ds,z in a)
                        for i,x in enumerate((fr/(scale*energy(t,t+l)),sr/(scale*energy(t+r,m)))):
                            largest[i]=max(largest[i],x)
                        seen=set()
                        count=Counter()
                        for ds,z in a:
                            x=(ds[l],ds[r],z[l:r])
                            if x in seen:continue
                            seen.add(x)
                            count[x[:2]]+=1
                        assert max(count.values())<=1+4*(1<<(r-l))/(t+l)
    print('checks',dict(c))
    print('maximum observed ratios without middle weights',largest)
if __name__=='__main__':main()
