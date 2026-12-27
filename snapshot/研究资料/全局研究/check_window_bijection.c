#include <stdint.h>
__declspec(dllexport) int tally(int n, int b, int ell, int h, int delta, uint8_t *cnt, int64_t *stats) {
    const int L=n-b*ell-h, M=1<<n, S=M+(1<<ell)+delta-L;
    const int gap=n-ell;
    int64_t fail=0;
    for (int init=1; init<=S; ++init) {
        int z=init, m=S, good=z>2;
        unsigned code=0;
        for (int i=0; i<=b; ++i) {
            for (int j=0; j<(i==0?0:gap); ++j) {
                z+=z; ++m; z-=m&-(z>=m);
                good&=(z>2);
            }
            int len=(i==0?L:ell)+(i==b?h:0);
            for (int j=0; j<len; ++j) {
                z+=z; ++m; unsigned q=z>=m;
                z-=m&-(int)q;
                good&=(z>2);
                code=code*2+q;
            }
        }
        if (m!=M+(1<<ell)+delta+n*b+h || code>=(unsigned)M) return -1;
        if(!good) {++fail;continue;}
        if (cnt[code]<2) ++cnt[code];
    }
    stats[0]=S; stats[1]=fail;
    return 0;
}
