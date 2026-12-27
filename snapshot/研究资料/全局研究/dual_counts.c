/* Track exact carries for 3*x+W(x) and all their cardinalities.
   One bit for each allowed carry; the two children are disjoint. */
typedef unsigned int u32;
typedef unsigned long long u64;
static inline u32 half(u64 y) {
#ifdef __BMI2__
    return (u32)__builtin_ia32_pext_di(y,0x5555555555555555ULL);
#else
    y&=0x5555555555555555ULL;
    y=(y|(y>>1))&0x3333333333333333ULL;
    y=(y|(y>>2))&0x0f0f0f0f0f0f0f0fULL;
    y=(y|(y>>4))&0x00ff00ff00ff00ffULL;
    y=(y|(y>>8))&0x0000ffff0000ffffULL;
    y=(y|(y>>16))&0xffffffffULL;
    return (u32)y;
#endif
}
void counts(u32 H,u32 *a,u32 *b,u32 *c){
    a[0]=1;
    c[3]=1;
    for(u32 s=3;s<H;s++){
        u32 N=(s+61)>>6;
        u32 off=(s+1)>>1, j=off>>5, shift=off&31;
        for(u32 i=0;i<2*N+3;i++) b[i]=0;
        u32 result=0;
        for(u32 i=0;i<N;i++) {
            u64 v=a[2*i]|((u64)a[2*i+1]<<32);
            u32 lo=half(v);
            u32 up=(s&1)?half(v>>1):lo;
            b[i]|=lo;
            u64 y=(u64)up<<shift;
            b[i+j]|=(u32)y;
            b[i+j+1]|=(u32)(y>>32);
            if(!(s&1)) result+=__builtin_popcount(lo);
        }
        c[s+1]=(s&1)?c[s]:result*2;
        u32 *tmp=a;a=b;b=tmp;
    }
}
