/* Absolute-value iteration. Detect 0 (center) as well as every value m-2. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef int64_t I;
API I absolute_checkpoint(I m,I end,I *v) {
    I y=*v;
    while(m<end) {
        ++m;
        y=2*y-m;
        y=y<0?-y:y;
        if(!y || y==m-2) break;
    }
    *v=y;
    return m;
}
