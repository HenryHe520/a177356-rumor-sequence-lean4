/* The even layer 2n carries r=2y.  On a true zero reset to y=1 and
   retain the edge label.  Secondary implementation uses the folded
   variable alone, with no access to the label. */
#include <stdint.h>
typedef uint64_t U;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
/* run from layer 2n to the next marked arrival or layer 2*end.
   label 1=U (via 1), 2=V (via n+2), 3=Z (true zero), 0=cut. */
API U next_event(U n, U y, U end, U *result) {
    while (n < end) {
        const U a=4*y;
        const U odd=2*n+1;
        const U u = a < odd ? a : a-odd;
        ++n;
        y = u < n ? u : u-n;
        if (y<=1) {
            result[0]=1;
            result[1]= !y ? 3 : (u==1 ? 1 : 2);
            return n;
        }
    }
    result[0]=y; result[1]=0;
    return n;
}
/* The tent operation is exact also at the centre.
   d is a full folded residue, at layer m. */
API U tent_event(U m, U d, U end, U *result) {
    while (m < end) {
        U a=d+d;
        ++m;
        U b=m+2-a;
        d= a < b ? a : b;
        if (d==2 && !(m&1)) {
            result[0]= (a==2 && b!=2) ? 1 : 2;
            return m;
        }
    }
    result[0]=0;
    return m;
}
