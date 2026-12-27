"""All phase checks of the nonlinear transform and two-scale covering inequality."""
import numpy as np
from check_quenched_fourth import P

def main(H=12):
    result=[(np.ones(1),)*3]
    tests=tt=0
    print("h mean_hP mean_PL mean_abs_PL_minus2 mean_transform_error")
    for h in range(1,H+1):
        m=1<<h
        p,L,great,small=(np.empty(m) for _ in range(4))
        errors=[]
        for s in range(m):
            a=P(s,h)
            L[s]=(a@a)/m
            p[s]=np.count_nonzero(a)/m
            # exact reference split at ceil(h**(11/12))
            k=1
            while k**12<h**11:
                k+=1
            great[s]=np.count_nonzero(a>=k)/m
            small[s]=a[a<k].sum()/m
            lam=h**(1/12)
            B=-h*np.expm1(-a*lam/h).mean()
            v=lam/(1+lam*(L[s]-1)/(2*h))
            errors.append(abs(B-v))
            assert small[s]*lam<=2*B+1.e-10
            if h>1:
                assert h*great[s]*(1-1/h)<=-h*np.expm1(-a*lam*np.log(h)/h).mean()+1.e-10
            assert B<=h*p[s]+1.e-10
            tt+=1
        result.append((p,great,small))
        u=np.arange(m)
        for l in range(1,h):
            b=h-l
            _,big,X=result[l]
            pb=result[b][0]
            assert np.all(p<=big[u%(1<<l)]+X[u%(1<<l)]*pb[(u-l)%(1<<b)])
            tests+=m
        assert L.mean()==1+h*.5
        print(h,*(round(z,7) for z in (h*p.mean(),(p*L).mean(),np.mean(abs(p*L-2)),np.mean(errors))))
    print('phase depths',tt,'all splits',tests)
if __name__=='__main__':
    main()
