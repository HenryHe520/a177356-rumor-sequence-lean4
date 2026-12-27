/* Given two coprime coefficients, count all histories in the graph.
   Depth 60 suffices for the stated certificates. At most 2 predecessors
   per state, so each count is at most 2^60. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
API int certify(int a,int b,U *buf,U *maxima){
    const int c=a+b;
    if(a<=0 || b<=a || c>1024 || ((a|b)&1)==0) return -2;
    const int n=c*c;
    U *x=buf,*y=buf+n;
    int digits[4][2],cnt[4]={0};
    const int d[4]={0,a,b,c};
    for(int i=0;i<4;i++){
        int j=d[i]&3;
        if(cnt[j]>=2) return -3;
        digits[j][cnt[j]++]=d[i];
    }
    for(int i=0;i<n;i++) x[i]=1;
    for(int h=1;h<=60;h++){
        U top=0;
        for(int p=1;p<c;p++) for(int k=1;k<c;k++){
            int r=(2*p+4*c-k)&3;
            U v=0;
            for(int i=0;i<cnt[r];i++){
                int z=(k+digits[r][i])/2;
                int w=(p+z)/2;
                /* Both averages are strict interior integers. */
                v+=x[w*c+z];
            }
            y[p*c+k]=v;
            if(v>top)top=v;
        }
        maxima[h-1]=top;
        if((h&1)==0 && top<((U)1<<(h/2))) return h;
        U *tmp=x;x=y;y=tmp;
    }
    return 0;
}
