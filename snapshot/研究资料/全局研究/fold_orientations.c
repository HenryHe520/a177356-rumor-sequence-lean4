/* Eight unrestarted ordinary residues at even layers. A zero is absorbing. */
#include <stdint.h>
typedef uint64_t U;
typedef U V __attribute__((ext_vector_type(8)));
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
API U eight(U start,U end,U *p,U *previous){
    V v={p[0],p[1],p[2],p[3],p[4],p[5],p[6],p[7]};
    U m=start;
    while(m<end){
        U odd=m+1,even=m+2;
        V u=v+v;
        u=(u>=odd)?(u-odd):u;
        V w=u+u;
        w=(w>=even)?(w-even):w;
        m=even;
        if(__builtin_reduce_or((w<=2)&(v!=0))){
            for(int i=0;i<8;i++)previous[i]=v[i];
            v=w;
            break;
        }
        v=w;
    }
    for(int i=0;i<8;i++)p[i]=v[i];
    return m;
}
