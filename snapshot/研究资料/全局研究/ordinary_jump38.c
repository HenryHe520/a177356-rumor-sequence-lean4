/* Ordinary absorbing remainder, two steps per iteration.
   At layer 2*n store u=z/2, 0<=u<n. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef int64_t I;
typedef I V __attribute__((ext_vector_type(4)));
/* Disjoint pieces of the state table can be processed in parallel. */
API void direct_jump(I n,I count,I steps,I *data) {
    for (I offset=0;offset<count;offset+=16){
        I length=count-offset<16?count-offset:16;
        V x[4]={{0,0,0,0},{0,0,0,0},{0,0,0,0},{0,0,0,0}};
        for (I j=0;j<length;j++) x[j>>2][j&3]=data[offset+j];
        for (I i=n;i<n+steps;i++){
            V a=(V){0,0,0,0}+(2*i+1), b=(V){0,0,0,0}+(i+1);
            #pragma clang loop unroll(full)
            for (int j=0;j<4;j++){
                V y=x[j]<<2;
                y-=(y>=a)&a;
                y-=(y>=b)&b;
                x[j]=y;
            }
        }
        for (I j=0;j<length;j++) data[offset+j]=x[j>>2][j&3];
    }
}
