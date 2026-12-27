/* For phase difference d compute upper bounds via nonnegative integer transfer.
   f[t,j] is the excess of the fibre size of j above its row minimum. */
typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned short u16;
#define ONCE __declspec(dllexport)
ONCE void phase_cost(u32 h,u16 *cost,u32 *f,u32 *w,u32 *mins) {
    u32 n=1u<<h;
    w[0]=0;
    for(u32 k=0;k<h;k++)
        for(u32 x=0;x<(1u<<k);x++) w[x+(1u<<k)]=(w[x]+(k<<k))&(n-1);
    for(u32 t=0;t<n;t++){
        for(u32 i=0;i<n;i++) f[i]=0;
        for(u32 i=0;i<n;i++) f[(t*i-w[i])&(n-1)]++;
        u32 lo=n;
        for(u32 i=0;i<n;i++) if(f[i] && f[i]<lo) lo=f[i];
        mins[t]=lo;
        for(u32 i=0;i<n;i++) cost[t*n+i]=f[(t*i-w[i])&(n-1)]-lo;
    }
}
/* Rounding up makes the bound valid even for very small entries.
   Input multiplier at row j is ceil(2^(48-beta*j)). */
ONCE void paired(u32 h,u32 d,u32 runs,u16 *cost,u64 *weight,u64 *res,u64 *v,u64 *out) {
    u32 n=1u<<h, b=n/2;
    long long shift=0;
    for(u32 i=0;i<b;i++) v[i]=1ull<<48;
    for(u32 t=0;t<runs*n;t++){
        u16 *base=cost+(t&(n-1))*n;
        u16 *alt=cost+((t+d)&(n-1))*n;
        u64 max=0;
        for(u32 i=0;i<b;i++){
            unsigned __int128 p=(unsigned __int128)v[i/2]*weight[base[i]+alt[i]];
            u32 j=i+b;
            p+=(unsigned __int128)v[j/2]*weight[base[j]+alt[j]];
            out[i]=(u64)((p+((1ull<<48)-1))>>48);
            if(out[i]>max)max=out[i];
        }
        if(!max){res[0]=t+1;res[1]=res[2]=0;return;}
        u32 right=max>=(1ull<<60)?12:0;
        u32 left=max<(1ull<<44)?12:0;
        shift+=((int)right-(int)left);
        for(u32 i=0;i<b;i++)v[i]=((out[i]+((1ull<<right)-1))>>right)<<left;
    }
    u64 max=0;
    for(u32 i=0;i<b;i++) if(v[i]>max)max=v[i];
    res[0]=0;res[1]=(u64)(shift+((long long)1<<50));res[2]=max;
}
ONCE void tropical(u32 h,u32 d,u32 runs,u16 *cost,u32 *res,u32 *v,u32 *out) {
    u32 n=1u<<h,b=n/2;
    for(u32 i=0;i<b;i++)v[i]=0;
    for(u32 t=0;t<runs*n;t++){
        u16 *base=cost+(t&(n-1))*n,*alt=cost+((t+d)&(n-1))*n;
        for(u32 i=0;i<b;i++){
            u32 j=i+b;
            u32 a=v[i/2]+base[i]+alt[i];
            u32 f=v[j/2]+base[j]+alt[j];
            out[i]=a<f?a:f;
        }
        for(u32 i=0;i<b;i++)v[i]=out[i];
    }
    u32 best=v[0];
    for(u32 i=1;i<b;i++)if(v[i]<best)best=v[i];
    res[0]=best;
}
