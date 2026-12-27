/* Exact rejection modulo 2^64 for the terminal zero test at P=q=y=1. */
#include <stdint.h>
typedef uint64_t U;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
static inline U W(U x) {
    U a=0;
    for (int i=1;i<64;i*=2) {
        U m=(~0ULL/((1ULL<<i)+1))<<i;
        a+=(x&m)*i;
    }
    return a;
}
API U block(U k, int j, U c) {
    U a=1;
    for(int i=0;i<j;++i) a=a*((j-i)*k-c)+W(a);
    return a;
}
/* root is floor(2^N * lambda) in little endian, N+2 bits or more.
   Return the number of survivors, record n and offset of the first cap. */
API U test(const unsigned char *root,int N,int j,int r,int lo,int hi,U cap,int *out,U *hist) {
    U f=0,count=0;
    for(int n=-1;n<=N;++n) {
        f=(f<<1)|((root[(N-n)>>3]>>((N-n)&7))&1u);
        if(n<32)continue;
        U c=(U)j*n+r;
        for(int u=lo;u<=hi;++u) {
            U k=f+n+(U)u;
            U a=block(k,j,c);
            if(!(a&65535)) ++hist[0];
            if(!(a&0xffffffffULL)) ++hist[1];
            if(!a) {
                if(count<cap) {
                    out[2*count]=n;
                    out[2*count+1]=u;
                }
                ++count;
            }
        }
    }
    return count;
}
