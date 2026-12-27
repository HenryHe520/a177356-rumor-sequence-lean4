/* Signed version of the absolute checkpoint, with an independent sign at every cut.
   w_i = 2 v_i - (i+2), using v_i=i at a true ordinary zero. */
#include <stdint.h>
typedef int64_t I;
typedef I V __attribute__((ext_vector_type(4)));
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
/* 12 even starting layers, steps an even count of layers.
   Keep any hit strictly before the supplied endpoint out of a successful replay. */
API void orient_blocks(I steps, I *starts, I *values, I *flags) {
    V n[3],w[3],f[3];
    for (int j=0;j<3;j++) for (int i=0;i<4;i++){
        n[j][i]=starts[4*j+i];w[j][i]=values[4*j+i];f[j][i]=flags[4*j+i];
    }
    for(I x=0;x<steps;x+=2){
        #pragma clang loop unroll(full)
        for (int j=0;j<3;j++){
            V u=w[j], m=n[j]+1;
            V t=u+u+((u<0)?m:-m);
            m+=1;
            V a=t+t+((t<0)?m:-m);
            f[j]-=(u==0)|(u==n[j]-2)|(u==2-n[j]);
            n[j]=m;w[j]=a;
        }
    }
    for (int j=0;j<3;j++) for (int i=0;i<4;i++){
        starts[4*j+i]=n[j][i];values[4*j+i]=w[j][i];flags[4*j+i]=f[j][i];
    }
}
