#include <stdint.h>
// f[i] is the smallest divisor >1 of i which is not a divisor of b.
// A prime power is enough. Only gaps below span are tested.
__declspec(dllexport) uint64_t find_suffix(unsigned b,unsigned n,unsigned span,uint16_t *f){
    for(unsigned d=2;d<=span;d++)if(b%d)
        for(unsigned j=d;j<=n;j+=d)if(!f[j])f[j]=d;
    unsigned rmin=n+1, lmin=0;
    for(unsigned l=2;l+1<rmin;l++){
        unsigned p0=(l%2==0)?2:f[l]; // b=1 or 2
        if(!p0||p0>span || l+p0>=rmin)continue;
        unsigned r=l+p0;
        for(unsigned j=l+1;j<=r;j++){
            if(!f[j])break;
            if(j-l<f[j] && r<j+f[j])r=j+f[j];
            if(r>=rmin||r-l>span)break;
            if(j==r){
                rmin=r;
                lmin=l;
                break;
            }
        }
    }
    return ((uint64_t)lmin<<32)|rmin;
}
