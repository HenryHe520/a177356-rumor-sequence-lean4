"""Exact checks for the shared-prefix second moment and the two survival trees."""
import numpy as np
from check_gap_condition import weights


def check(g,q):
    n=1<<q
    rows=min(1<<9,n)
    v=np.arange(n,dtype=np.int64)
    w=np.array(weights(q))
    raw=np.zeros(q+1,dtype=np.int64)
    dead=raw.copy()
    sq=raw.copy()
    for begin in range(0,n,rows):
        t=np.arange(begin,begin+rows)[:,None]
        live=[]
        # Enumerate all image sets separately. The two halves of a prefix must
        # be read with the initial y block first.
        for Q in range(g,q+1):
            h=Q-g
            d=1<<Q
            mask=d-1
            earlier=((t+h)*v[:d]-w[:d])&mask
            ok=np.ones((rows,d),dtype=bool)
            ok[np.arange(rows)[:,None],earlier]=False
            a=v[:d]&((1<<h)-1)
            target=((t+h)*a-w[a]+(v[:d]-a))&mask
            live.append(np.take_along_axis(ok,target,axis=1))
            if h:
                assert not (live[-1]&~live[-2].repeat(2,axis=1)).any()
            if g==1:
                # Compare independently with odd difference pairing for even T.
                odd=earlier[:,:1<<h]^(1<<h)
                seen=np.zeros_like(ok)
                seen[np.arange(rows)[:,None],earlier[:,:1<<h]]=True
                paired=np.take_along_axis(seen,odd,axis=1)
                assert not live[-1][:,:1<<h].any()
                assert not live[-1][1::2].any()
                assert (live[-1][::2,1<<h:]==~paired[::2]).all()
        count=live[-1].astype(np.int64)
        for Q in range(q,g-1,-1):
            h=Q-g
            if Q<q:
                count=count.reshape(rows,1<<Q,2).sum(axis=2)
            alive=live[h]
            assert (count[~alive]==0).all()
            raw[Q]+=int(alive.sum())
            dead[Q]+=int((alive&(count==0)).sum())
            sq[Q]+=int((count*count).sum())
            # Count the two linked continuations explicitly by XOR on the suffix.
            if q<=9:
                both=sum(int((live[-1]&live[-1][:,v^i]).sum()) for i in range(1<<(q-Q)))
                assert both==int((count*count).sum())
            # Second path may ignore all new restrictions up to depth K-1.
            K=min(q+1,Q+2)
            loose=np.ones((rows,n),dtype=bool)
            for i in range(K,q+1):
                h2=i-g
                mask=(1<<i)-1
                a=(v>>(q-i))&((1<<h2)-1)
                target=((t+h2)*a-w[a]+((v>>(q-g))<<h2))&mask
                hit=np.zeros((rows,1<<i),dtype=bool)
                for b in (0,1):
                    x=v[b:1<<i:2]
                    image=((t+h2)*x-w[x])&mask
                    hit[np.arange(rows)[:,None],image]=True
                    bad=np.take_along_axis(hit,target,axis=1)
                    loose&=~(bad&((a&1)!=b))
                    hit.fill(False)
            if K<=q+1:
                full=loose&live[K-1-g].repeat(1<<(q-K+1),axis=1)
                assert (full==live[-1]).all()
            loose_count=loose.reshape(rows,1<<Q,-1).sum(axis=2)
            assert (loose_count>=count).all()
    for Q in range(g,q+1):
        # Conditional relative squared error on survivors. Use integers until display.
        a,b=q*q,Q*Q*(1<<(q-Q))
        err=a*a*int(sq[Q])-2*a*b*int(raw[q])+b*b*int(raw[Q])
        assert err>=int(dead[Q])*b*b
        if q==12 and Q in (4,6,8,10,11,12):
            print("g,Q,q",g,Q,q,"live",int(raw[Q]),"lost",int(dead[Q]),
                  "fraction",round(dead[Q]/raw[Q],6),"squared",round(err/(b*b*int(raw[Q])),6))
    return n*n


if __name__=="__main__":
    print("phases times leaves",sum(check(g,q) for g in (1,2,3,4) for q in (7,8,9)))
    print("phases times leaves",sum(check(g,12) for g in (1,3)))
