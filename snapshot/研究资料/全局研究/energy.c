/* Normalized pair correlation on the integers, or modulo the word denominator.
   Exploratory double precision, sampled only at checkpoints. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
API void run_energy(int t, int end, int periodic, double *a, double *b,
                    int count, int *points, double *rows) {
    for(int k=0;k<=t+1;k++) a[k]=(periodic || !k) ? 1.0 : 0.0;
    int row=0;
    double e=periodic ? (double)t*t : t;
    for(int n=t;n<=end;n++) {
        if(row<count && n==points[row]){
            double m=a[0], f=n*a[0];
            for(int k=1;k<=n;k++) {
                m+=2*a[k]; f+=2*(n-k)*a[k];
            }
            double *r=rows+(row++)*6;
            r[0]=a[0]; r[1]=a[1]; r[2]=m; r[3]=f;
            r[4]=n ? (m-2*f/n)/a[0] : 0;
            r[5]=f ? (f>=e ? f-e : e-f)/f : 0;
        }
        if(n==end) break;
        int h=n+1;
        double m=a[0];
        for(int k=1;k<=n;k++) m+=2*a[k];
        e+=m;
        for(int k=0;k<=h+1;k+=2) b[k]=a[k/2];
        for(int k=1;k<=h+1;k+=2) b[k]=0;
        for(int k=h%2;k<=h;k+=2) b[k]+=0.5*(a[(h-k)/2]+a[(h+k)/2]);
        /* k=h+1 has the wrong parity for the two opposite-digit terms. */
        double *tmp=a; a=b; b=tmp;
    }
}
