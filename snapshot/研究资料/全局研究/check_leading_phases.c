#include <stdint.h>
// Exact positive-integer dynamics. out stores 64 leading bits, aligned to bit 63.
__declspec(dllexport) int evolve(unsigned n,unsigned a,unsigned J,unsigned cap,
    uint32_t *u,uint64_t *out,uint32_t *lg,uint32_t *trail){
    uint64_t W[256]={0};
    for(unsigned v=1;v<256;++v)
        for(unsigned k=0;k<8;++k) if((v>>k)&1)W[v]+=(uint64_t)k<<k;
    unsigned used=1; u[0]=1;
    for(unsigned i=0;i<=J;++i){
        if(!used || used+1>=cap || !u[used-1])return 1;
        unsigned h=0;
        while(!u[h])++h;
        unsigned lo=32*h+__builtin_ctz(u[h]);
        unsigned b=__builtin_clz(u[used-1]);
        unsigned top=32*used-1-b;
        if(i && top>=n+trail[i-1]-1)return 2;
        if(i && lo<trail[i-1])return 3;
        uint64_t q=(uint64_t)u[used-1]<<(32+b);
        if(used>1)q|=(uint64_t)u[used-2]<<b;
        if(used>2 && b)q|=u[used-3]>>(32-b);
        out[i]=q;
        lg[i]=top;
        trail[i]=lo;
        if(i==J)break;
        uint64_t c=a+(i+1)*(uint64_t)n;
        if(c<top+10 || c>=(1ULL<<48))return 4;
        uint64_t carry=0;
        for(unsigned j=h;j<used;++j){
            uint64_t x=u[j];
            uint64_t w=W[x&255]+((W[(x>>8)&255]+8*((x>>8)&255))<<8)
                      +((W[(x>>16)&255]+16*((x>>16)&255))<<16)
                      +((W[x>>24]+24*(x>>24))<<24);
            __uint128_t y=carry+(__uint128_t)(c-32*j)*x-w;
            if(j==h)y+=2ULL<<(lo%32);
            u[j]=(uint32_t)y;
            carry=y>>32;
        }
        while(carry){u[used++]=(uint32_t)carry;carry>>=32;}
    }
    return 0;
}
