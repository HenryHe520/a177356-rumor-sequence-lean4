#include "check_endpoint_law.c"

/* last[r] records the last obstruction at depths 2,...,h-1.
   At depth h the fixed-depth test can then be advanced cyclically. */
EXPORT_FN int advance_shared(uint32_t h, const uint16_t *bins, uint8_t *last,
                            const uint32_t *k, uint32_t nk, const uint32_t *w,
                            uint32_t nw, uint32_t *out) {
    if (h<2 || h>29) return -1;
    uint32_t n=1u<<h, mask=n-1;
    for (uint32_t r=n/2;r<n;r++) last[r]=last[r-n/2];
    uint32_t lead=0;
    while (lead<n && !bins[lead]) lead++;
    if (lead==n) return -2;
    uint32_t gap=lead;
    for(uint32_t j=n;j>0;j--) {
        uint32_t s=j-1, r=(s-h)&mask;
        if (bins[s]) gap=0;
        else gap++;
        for(uint32_t u=0;u<nk;u++) {
            if (last[r]>=k[u] || k[u]>h) continue;
            uint32_t *v=out+u*(3+nw);
            v[0]++;
            if (gap>v[1]) {
                v[1]=gap;
                v[2]=n+r;
            }
            for(uint32_t l=0;l<nw;l++) v[l+3]+=gap>=w[l];
        }
        if(bins[s]) last[r]=(uint8_t)h;
    }
    return 0;
}
