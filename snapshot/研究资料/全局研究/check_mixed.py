"""Checks for the mixed odd multipliers, affine frequency shift and real endpoints."""
from collections import Counter
from itertools import product
import numpy as np
from check_typical import F, W, X, H
from check_terminal import slopes

count = Counter()
error = Counter()


def close(key, a, b):
    err = np.max(np.abs(a-b),initial=0)
    error[key] = max(error[key],float(err))
    assert err<=1.e-8,(key, err)


def weights_and_tilt():
    for b in range(2,H+1):
        q=1<<b
        xi=X[b][1::2]
        s=X[b][:,None]
        prod=np.ones((q,q//2))
        prefixes=[np.ones((1,1))]
        for i in range(1,b+1):
            p=1<<i
            factor=2*np.cos(np.pi*((s-b+i)*xi%p)/p)**2
            if i>=2:
                m=p//2
                choose=factor[:p,:m].reshape(2,m,2,m//2)
                close('lift_sum',choose.sum(0),2)
                count['lift_pairs']+=m*m
            if i>=5:
                z=np.log2(np.where(factor>1.e-15,factor,1))
                k=1<<(i-4)
                lo=prefixes[i-4]
                a=(prod*factor*z).reshape(-1,k,q//k,k//2).mean((0,2))
                assert np.all(a<=.499*lo+1.e-10)
                count['conditional_logs']+=int(lo.size)
            prod*=factor
            prefixes.append(prod[:p,:p//2].copy())
        close('unit_mass',prod.mean(0),1)
        count['frequency_masses']+=len(xi)
        if b>5:
            continue
        for mul in xi:
            bit=[(X[b]>>j)&1 for j in range(b)]
            for choice in product([1,mul],repeat=b):
                image=sum((bit[j][None,:]*choice[j]*(1<<j)*(s-j)) for j in range(b))%q
                records=np.array([np.bincount(row,minlength=q) for row in image])
                mult=np.take_along_axis(records,image,axis=1)
                assert np.all(2*mult.sum(0)==(2+b)*q)
                count['mixed_word_means']+=q
            for shift in [0,1,3]:
                angle=xi[None,:]
                factors=[]
                for i in range(1,b+1):
                    p=1<<i
                    ordinary=2*np.cos(np.pi*((s-b+i)*angle%p)/p)**2
                    changed=2*np.cos(np.pi*(((s-b+i)*mul*angle+shift)%p)/p)**2
                    factors.append((ordinary+changed)/2)
                mix=np.prod(factors,axis=0)
                explicit=np.zeros_like(mix)
                for choice in product([0,1],repeat=b):
                    phi=np.zeros((q,q),dtype=np.int64)
                    off=np.zeros(q,dtype=np.int64)
                    for j,c in enumerate(choice):
                        phi+=bit[j][None,:]*(1<<j)*(s-j)*(mul if c else 1)
                        off+=bit[j]*shift*(1<<j)*c
                    sums=np.exp(2j*np.pi*((phi[:,:,None]*xi+off[None,:,None])%q)/q).sum(1)
                    explicit+=np.abs(sums)**2/(q*q)
                close('mixed_product',explicit,mix)
                count['mixed_shift_terms']+=mix.size


def lifted_slopes():
    for n in range(2,H+1):
        m=1<<n
        u=X[n][1::2]
        inv=np.array([pow(int(z),-1,m) for z in u])
        for r in (0,1,-1,5,16):
            f=slopes(n,r)
            for h in (2*n-1,2*n):
                for i in range(1,n+1):
                    g=((f-h+i)*inv)%m
                    for p in range(1,n):
                        a=np.arange(m//2)^(1<<(p-1))
                        assert np.all((g[a]-g-((p+h-i)<<p))%(2<<p)==0)
                        count['bit_flip_terms']+=len(u)


def fourier_sum():
    for h in range(3,H+1):
        n=(h+1)//2
        b=h-n
        p=1<<n
        q=1<<b
        m=p*q
        odds=X[n][1::2]
        inv=np.array([pow(int(z),-1,m) for z in odds])
        tone=np.exp(2j*np.pi*np.arange(m)/m)
        # normalized transform with positive exponential
        phat=np.array([np.fft.ifft(np.bincount(row,minlength=q)) for row in F[b]])
        for r,t in [(0,0),(1,1),(0,1),(1,3),(0,2),(1,17),(3,-1)]:
            sx=slopes(h,r)
            sy=slopes(h,t)
            u0=sx[:p//2]
            v0=sy[:p//2]
            s=(u0-n)%q
            exact=(u0[:,None]-p*inv[:,None]*F[b][s])%m
            assert np.array_equal(exact,sx.reshape(q,-1).T)
            count['linearized_slopes']+=sx.size
            a,c=np.nonzero(u0[:,None]%p==v0[None,:]%p)
            freq=np.unique(np.r_[np.arange(min(35,m)),m-1,m//2])
            direct=np.fft.ifft(np.bincount(sx,minlength=m)*np.bincount(sy,minlength=m))[freq]
            bound=np.zeros(len(freq))
            computed=np.zeros(len(freq),dtype=np.complex128)
            z=X[b][None,:]
            for j,l in enumerate(freq):
                first=phat[s[a,None],(-(z+l)*inv[a,None])%q]
                last=phat[s[a,None],(z*inv[c,None])%q]
                phase=tone[((z+l)*u0[a,None]-z*v0[c,None])%m]
                block=first*last*phase
                computed[j]=block.sum()/p
                bound[j]=np.abs(block).sum()/p
                count['two_endpoint_modes']+=int(block.size)
            close('two_endpoint_fourier',computed,direct)
            assert np.all(np.abs(direct)<=bound+1.e-10)


def extended_history():
    for N in [64,113,128,257,384,512]:
        level=np.arange(N,2*N,dtype=np.int64)
        for h in range(N.bit_length()-2, N.bit_length()+4):
            q=1<<h
            start=level-h
            y=np.arange(1,2*N)[None,:]
            z=np.broadcast_to(y,(N,2*N-1)).copy()
            for j in range(1,h):
                z=(2*z)%(start+j)[:,None]
            terminal=2*z-level[:,None]
            odd=np.arange(1,q,2)
            w=sum((odd&(1<<j))*j for j in range(h))
            for r in [0,1,2,5,N//4]:
                actual=((terminal==r)&(y<=start[:,None])).sum(1)
                pairs=((level[:,None]*odd-w+r)%q)==0
                form=pairs.sum(1)
                assert np.all(form>=actual)
                L=N.bit_length()-1-4
                assert (form-actual).sum()<=h*2**(h-L)*(1+N/q)
                i,j=np.where(pairs)
                val=(level[i]*odd[j]-w[j]+r)//q
                legal=(val>0)&(val<=start[i])
                for pos in range(h-1,-1,-1):
                    step=level[i]-pos
                    val=2*val-((odd[j]>>pos)&1)*step
                    legal&=(val>=0)&(val<step)
                assert np.all(val==r)
                assert np.array_equal(np.bincount(i[legal],minlength=N),actual)
                for x in odd[j[~legal]]:
                    assert '1'*L in bin(int(x))
                count['out_of_range_words']+=int((~legal).sum())
                count['real_endpoints']+=int(legal.sum())
                count['level_target_checks']+=N


if __name__=='__main__':
    weights_and_tilt()
    lifted_slopes()
    fourier_sum()
    extended_history()
    for key,val in sorted(count.items()):
        print(key,int(val))
    for key,val in sorted(error.items()):
        print('max_float_error',key,'%.3g'%val)
    print('all checks passed')
