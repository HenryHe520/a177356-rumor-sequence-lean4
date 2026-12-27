/* Sum positive-representative quotient digits for both temporal parities.
   t,w and count vectors are signed, sums use -fwrapv and reduce modulo 2^64. */
#include <stdint.h>
typedef int64_t I;
typedef I V __attribute__((ext_vector_type(4)));
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
API void word_stats(I steps, I *state) {
    V n[3], w[3], o[3], e[3], s[3];
    for(int j=0;j<3;j++) for(int i=0;i<4;i++){
        I *p=state+4*j+i;
        n[j][i]=p[0]; w[j][i]=p[12];
        o[j][i]=p[24]; e[j][i]=p[36]; s[j][i]=p[48];
    }
    for(I r=0;r<steps;r+=2){
        #pragma clang loop unroll(full)
        for(int j=0;j<3;j++){
            V m=n[j]+1, z=w[j], u=(z>=0);
            V a=z+z+(u?-m:m);
            V b=m+1, v=(a>=0);
            V y=a+a+(v?-b:b);
            o[j]-=u; e[j]-=v;
            s[j]+=(m&u)+(b&v);
            n[j]=b; w[j]=y;
        }
    }
    for(int j=0;j<3;j++) for(int i=0;i<4;i++){
        I *p=state+4*j+i;
        p[0]=n[j][i];p[12]=w[j][i];
        p[24]=o[j][i];p[36]=e[j][i];p[48]=s[j][i];
    }
}
