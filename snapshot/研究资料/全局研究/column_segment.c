/* Separately verify a prime gap bound and rule out short Fourier suffixes.
   For b=1 or b=2. Include starts l in [lo,hi), with span additional lookahead. */
#include <stdint.h>
typedef uint64_t U;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
API void segment(U lo,U hi,U last,unsigned span,unsigned b,
                 uint16_t *f,uint8_t *mark,unsigned *primes,unsigned cnt,U *out){
    U n=hi+span;
    if(n>last+1)n=last+1;
    for(unsigned i=0;i<cnt;i++){
        U p=primes[i];
        if(p*p>=hi)break;
        U first=((lo+p-1)/p)*p;
        if(first<p*p)first=p*p;
        for(U j=first;j<hi;j+=p)mark[j-lo]=1;
    }
    U prev=out[0],gap=out[1],gapend=out[2],pi=out[3];
    for(U i=lo;i<hi;i++)if(!mark[i-lo]){
        if(prev && gap<i-prev){gap=i-prev;gapend=i;}
        prev=i;pi++;
    }
    out[0]=prev;out[1]=gap;out[2]=gapend;out[3]=pi;
    /* f[x] = first divisor of x not dividing b, or zero if greater than span. */
    for(unsigned d=2;d<=span;d++){
        if(b%d==0)continue;
        // Composite candidates other than 4 for b=2 can be skipped.
        unsigned omit=0;
        if(d!=4 || b!=2)for(unsigned q=2;q*q<=d;q++)
            if(d%q==0){omit=1;break;}
        if(omit)continue;
        for(U j=((lo+d-1)/d)*d;j<n;j+=d)if(!f[j-lo])f[j-lo]=d;
    }
    U first_l=out[4],first_r=out[5],candidates=out[6];
    for(U l=lo;l<hi;l++){
        unsigned d0=(l%2==0)?2:f[l-lo];
        if(!d0 || l+d0>=n)continue;
        U r=l+d0;
        for(U j=l+1;j<=r;j++){
            unsigned d=f[j-lo];
            if(!d)break;
            if(j-l<d && r<j+d)r=j+d;
            if(r>=n||r-l>span)break;
            if(j==r){
                candidates++;
                if(!first_r || r<first_r){first_r=r;first_l=l;}
                break;
            }
        }
    }
    out[4]=first_l;out[5]=first_r;out[6]=candidates;
}
