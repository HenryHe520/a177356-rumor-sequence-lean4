/* First exit from the interior to decode W(x)=p 2^l.
   Record which branch is used at that step. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
API U exit_position(U l,U p,U *out){
    U s=l,r=p,hits=0;
    while(r && r<s-2){
        s--;
        U x=r+r;
        hits+=x>=s;
        r=x>=s?x-s:x;
    }
    out[0]=r;out[1]=hits;
    return s;
}
