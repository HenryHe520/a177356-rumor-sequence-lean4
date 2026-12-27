/* C: bit k for 2k, D: bit d for 2d-1, A: bit v for 2v+1.
   Only used for 7<=h<=29. All arithmetic on residues is unsigned. */
#include <stdint.h>
typedef uint32_t I;
typedef uint64_t U;
#define API __declspec(dllexport)
static inline int bit(U*b,I p){return (int)((b[p>>6]>>(p&63))&1);}
static inline void set(U*b,I p){b[p>>6]|=1ULL<<(p&63);}
static inline void clear(U*b,I p){b[p>>6]&=~(1ULL<<(p&63));}
static I W[32768];
API void prepare(I h,U*C,U*D,U*A,U*Ct) {
    I N=1u<<(h-1);
    for(I x=1;x<32768;x++)W[x]=W[x&(x-1)]+__builtin_ctz(x)*(x&-x);
    for(I x=1;x<2*N;x+=2){
        I z=x>>15,w=W[x&32767]+((W[z]+15*z)<<15);
        I u=x;
        for(I k=0;k<4;k++)u*=2-x*u;
        set(C,((w*u)>>1)&(N-1));
    }
    /* Ct stores the projections in ranges [M,2M). */
    for(I k=0;k<N;k++)if(bit(C,k))set(Ct,N+k);
    for(I M=N/2;M;M/=2)
        for(I k=0;k<M;k++)if(bit(Ct,2*M+k)||bit(Ct,3*M+k))set(Ct,M+k);
    set(D,0);
    for(I j=2;j<=h;j++){
        I M=1u<<(j-1);
        for(I k=0;k<M/2;k++)if(bit(D,k))set(D,k+M/2);
        if(j%2)for(I k=0;k<M;k++)if(bit(Ct,M+k))clear(D,(k+M/2-j/2)&(M-1));
    }
    for(I i=0;i<N/64;i++)A[i]=~(U)0;
    for(I j=3;j<=h;j+=2)
        for(I k=(1u<<(j-2))+j/2;k<N;k+=1u<<(j-1))clear(A,k);
}
/* Remove C - (2d-1) from the target, count what remains. */
API I take(I h,U*C,U*left,I d) {
    I words=1u<<(h-7),ls=d>>6,k=d&63,n=0;
    for(I j=0;j<words;j++)if(left[j]){
        I i=(j+ls)&(words-1);
        U v=C[i]>>k;
        if(k)v|=C[(i+1)&(words-1)]<<(64-k);
        left[j]&=~v;
        n+=__builtin_popcountll(left[j]);
    }
    return n;
}
