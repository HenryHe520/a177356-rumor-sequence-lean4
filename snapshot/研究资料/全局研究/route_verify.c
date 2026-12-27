/* Independent replay. Each physical layer is evaluated directly. No
   division by two, folded state, or calls to the fast event search. */
#include <stdint.h>
typedef uint64_t U;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

/* The first visit to 0 or 2 must be exactly at the recorded event.
   The returned residue is the genuine one, before any restart. */
API U full_step(U m, U r, U limit, U *info) {
    U prev = r;
    while (m < limit) {
        ++m;
        prev = r;
        U q = r+r;
        r = q - (m & (U)-(q>=m));
        if ((r & ~(U)2)==0) break;
    }
    info[0] = prev;
    info[1] = r;
    return m;
}
