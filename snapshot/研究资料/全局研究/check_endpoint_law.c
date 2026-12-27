/* Count endpoint histories by solving the congruence once per odd word.
   For each suffix 0 <= i < 2^h, h+layer moves in the dyadic block.
   Unsigned arithmetic is reduced to 2^h after each inversion. */
#include <stdint.h>
#ifdef _WIN32
#define EXPORT_FN __declspec(dllexport)
#else
#define EXPORT_FN
#endif

EXPORT_FN int count_endpoints(uint32_t h, uint16_t *bins) {
    if (h<2 || h>30) return -2;
    const uint32_t n=1u<<h, mask=n-1;
    uint32_t weights[1<<15]={0};
    const uint32_t low=h/2, high=h-low;
    for (uint32_t a=1;a<(1u<<high);++a) {
        const uint32_t q=a>>1;
        weights[a]=2*(weights[q]+q);
    }
    const uint32_t cut=(1u<<low)-1;
    for (uint32_t x=1;x<n;x+=2) {
        uint32_t y=x;
        /* x*x=1 mod 8 when x is odd. Each iteration doubles precision. */
        for (int i=0;i<4;++i) y*=2u-x*y;
        const uint32_t t=x>>low;
        const uint32_t w=weights[x&cut]+((weights[t]+low*t)<<low);
        const uint32_t a=w*y & mask;
        const uint32_t b=(w-1)*y & mask;
        if ((a&1) || !(b&1) || ((x*y)&mask)!=1 || bins[a]==65535 || bins[b]==65535) return -1;
        bins[a]++;
        bins[b]++;
    }
    return 0;
}

EXPORT_FN int endpoint_histogram(uint32_t h, const uint16_t *bins, uint64_t *out) {
    const uint32_t n=1u<<h;
    for (uint32_t s=0;s<n;++s) {
        const uint32_t k=bins[s], r=s&1;
        if (r && (k&1)) return -1;
        out[(r<<16)+k]++;
    }
    return 0;
}
