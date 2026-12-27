/* Independent positive representatives and odd predecessor counts. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef uint8_t B;
API int fill_odd(U h,B *counts){
    if(!h||h>12||(h&1))return 0;
    U M=(U)1<<h;
    for(U x=0;x<M;x++){
        U w=0;
        for(U j=0;j<h;j++)w+=j*(x&((U)1<<j));
        U y=(M+w)>>1;
        for(U t=0;t<M;t++){
            B *p=counts+t*M+(y&(M-1));
            if(*p==255)return 0;
            ++*p;
            y-=x;
        }
    }
    return 1;
}
/* Start and end even, check centers at the start and after every two steps.
   Count endpoints e with d=e-h in the requested closed interval. */
API U advance_positive(U m,U v,U end,U h,U lo,U hi,const B *counts,U *out){
    U M=(U)1<<h;
    if(v*2==m+2)return 0;
    while(m<end){
        U n=m+1;
        U u=v*2;
        if(u>n)u-=n;
        m+=2;
        v=u*2;
        if(v>m)v-=m;
        if(2*v==m+2)return 0;
        if(m>=lo+h && m<=hi+h){
            if(v<=M || v+M>=m+2)out[256]++;
            else out[counts[(((m>>1)&(M-1))<<h)+((v>>1)&(M-1))]]++;
        }
        if(v==2)out[257]++;
        if(v==m)out[258]++;
    }
    return v;
}
