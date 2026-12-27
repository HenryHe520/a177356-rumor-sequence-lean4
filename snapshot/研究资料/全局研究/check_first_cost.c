/* Backwards dynamic program for (number of subtractions, termination length).
   0 means that the cost is above cap or the horizon ends too soon. At r=0
   an implicit zero-step termination is used only for a true transition to 0. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t I;
typedef uint64_t U;
API int down(int layer,int end,int cap,int h,I *a,I *b,U *hist,U *late,U *maxcount){
    const unsigned STOP=(unsigned)(cap+1)<<16;
    for(int m=layer;m>end;--m) {
        int s=m-1,mid=(m+1)/2;
        b[0]=0;
        for(int r=1;r<mid && r<s;++r){
            I v=a[2*r];
            b[r]=v?v+1:0;
        }
        for(int r=mid;r<s;++r){
            int j=2*r-m;
            I v=a[j];
            b[r]=((v||!j) && v+65537<STOP)?v+65537:0;
        }
        if(h>0){
            U count=0;
            int extra=0,K=h*53/100;
            for(int r=1;r<s;++r){
                I v=b[r];
                if(!v || (int)(v>>16)>K)continue;
                int steps=v&65535;
                if(steps>=512)return -1;
                ++hist[(v>>16)*512+steps];
                count++;
                extra|=(steps>21*h/20);
            }
            *late+=extra;
            if(count>*maxcount)*maxcount=count;
        }
        I *c=a;a=b;b=c;
    }
    return 1;
}
