/* Unrestarted simultaneous ordinary paths, from any even starting layer. */
#include <stdint.h>
typedef uint64_t U;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
static inline U go(U v,U m){
    U a=v+v;
    return a>=m?a-m:a;
}
API void ordinary16(U m,U stop,U *list){
    U a[16];
    for(unsigned i=0;i<16;i++)a[i]=list[i];
    for(;m<stop;m+=2){
        for(unsigned i=0;i<16;i++)a[i]=go(go(a[i],m+1),m+2);
    }
    for(unsigned i=0;i<16;i++)list[i]=a[i];
}
