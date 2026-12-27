/* Cover t in [u/D,(u+1)/D]. y(row,col) bounds the number of future
   pair words from single points in the indicated half-open box.
   Every value is saturated at 2^60; returns a depth certificate. */
#include <stdint.h>
typedef int32_t I;
typedef uint64_t W;
static inline W hi(W a,W b) {return a>b ? a:b;}
static inline W tri(const W *v) {return hi(hi(v[0],v[1]),v[2]);}
__declspec(dllexport) I box_scan(I D,I u,W *work,W *result,I hmax) {
    if(D<8 || (D&1) || u<0 || u>=D/2 || hmax<5 || hmax>100 || hmax%5) return -1;
    const W cap=(W)1<<60;
    I n=D*D;
    W *f=work,*y=work+n,*z=work+2*n+(D+2)*D;
    for(I i=0;i<n;++i) f[i]=1;
    for(I i=-(D+2)*D;i<n+(D+2)*D;++i) z[i]=0;
    I q=0;
    for(I h=1;h<=hmax;++h) {
        // z[r,j] considers all possible second coordinates in a single target row.
        for(I r=0;r<D;++r) {
            W *t=z+r*D; W *v=f+r*D;
            I j=(r+1)/2;
            I b=2*j-r;
            if(b) t[j-1]=v[0];
            t[j++]=b ? tri(v) : hi(v[0],v[1]);
            for(I k=b+2;k<D-1;k+=2) t[j++]=tri(v+k-1);
            if(j<D) t[j]=(b ? hi(v[D-2],v[D-1]) : v[D-1]);
        }
        W top=0;
        for(I i=0;i<D;++i) {
            W *a=z+2*i*D,*b=a-(u+1)*D,*c=a-(D-u)*D,*d=a-n;
            W *out=y+i*D;
            for(I j=0;j<D;++j) {
                W p=hi(a[j],a[j+D])+hi(d[j],d[j+D])
                  +hi(b[j],hi(b[j+D],b[j+2*D]))
                  +hi(c[j],hi(c[j+D],c[j+2*D]));
                if(p>cap) p=cap;
                out[j]=p;
                top=hi(top,p);
            }
        }
        if(h%5==0) {
            result[q++]=top;
            if(top<((W)1<<((h/5)*3))) return h;
        }
        W *tmp=f;f=y;y=tmp;
    }
    return 0;
}
