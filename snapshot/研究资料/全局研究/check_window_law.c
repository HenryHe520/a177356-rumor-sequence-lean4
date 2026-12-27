#include "check_endpoint_law.c"
/* Cyclic window summary. The lower endpoint of each window ranges over s
   modulo 2^h. Both types use the same s. */
EXPORT_FN void cyclic_windows(uint32_t h, const uint16_t *bins, uint64_t *res) {
    const uint32_t n=1u<<h, mask=n-1;
    uint32_t k[2]={0,0};
    for(uint32_t s=0;s<n+h-1;++s) {
        k[s&1]+=bins[s&mask]!=0;
        if(s>=h) k[(s-h)&1]-=bins[(s-h)&mask]!=0;
        if(s+1<h) continue;
        res[0]+=k[0]==0;
        res[1]+=k[1]==0;
        res[2]+=k[0]+k[1]==0;
        res[3]+=k[0]; res[4]+=k[1];
        res[5]+=k[0]*k[1];
        res[6]+=k[0]*k[0]; res[7]+=k[1]*k[1];
    }
}
/* y is the selected integer initial value at T.
   For t=1,...,h the new merges have depth g+t and target 2^t*y. */
EXPORT_FN int new_merges(uint32_t g, uint32_t h, uint32_t y,
      uint16_t *sum, uint8_t *points, uint16_t *hist, uint64_t *out) {
    if(h+g>30 || !h) return -2;
    uint32_t weights[1<<15]={0};
    for(uint32_t a=1;a<(1<<15);++a) weights[a]=2*(weights[a>>1]+(a>>1));
    for(uint32_t t=1;t<=h;++t) {
        uint32_t m=t+g, n=1u<<m, mask=n-1, low=m/2, cut=(1u<<low)-1;
        if(t>1) for(uint32_t u=0;u<n/2;++u) {
            sum[u+n/2]=sum[u]; points[u+n/2]=points[u];
        }
        for(uint32_t x=1;x<n;x+=2) {
            const uint32_t a=x>>low;
            const uint32_t w=weights[x&cut]+((weights[a]+low*a)<<low);
            uint32_t inv=x;
            for(int j=0;j<4;++j) inv*=2u-x*inv;
            uint32_t T=((w-(y<<t))*inv-t)&mask;
            if(sum[T]==65535 || hist[T]==65535) return -1;
            sum[T]++;
            if(!hist[T]++) points[T]++;
        }
        uint64_t no[2]={0,0}, total=0, active=0;
        for(uint32_t i=0;i<n;++i) {
            if(!sum[i]) no[i&1]++;
            total+=sum[i]; active+=points[i];
            hist[i]=0;
        }
        if(total!=((uint64_t)t)*n/2) return -3;
        out[4*t]=no[0];out[4*t+1]=no[1];out[4*t+2]=total;out[4*t+3]=active;
    }
    return 0;
}
