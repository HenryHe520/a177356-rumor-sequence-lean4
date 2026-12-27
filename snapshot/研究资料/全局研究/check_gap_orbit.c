#include <stdint.h>
#ifdef _WIN32
#define EXPORT_FN __declspec(dllexport)
#else
#define EXPORT_FN
#endif
/* count all visits, stopping after the first zero for each starting value */
EXPORT_FN int replay_gap(uint32_t t, uint32_t h, uint32_t *counts) {
    if (t>0x3fffffff || h>0x3fffffff) return -1;
    for (uint32_t y=1;y<=t;y++) {
        uint32_t z=y;
        for (uint32_t i=1;i<=h;i++) {
            uint32_t u=2*z, m=t+i;
            z=u>=m ? u-m : u;
            if(z<=2) counts[3*i+z]++;
            if(!z) break;
        }
    }
    return 0;
}
