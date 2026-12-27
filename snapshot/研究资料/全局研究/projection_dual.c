/* Cover t in [u/D,(u+1)/D]. y(row,col) bounds the number of future
   pair words from single points in the indicated half-open box.
   Every value is saturated at 2^60; returns a depth certificate. */
#include <stdint.h>
typedef int32_t I;
typedef double W;
static inline W hi(W a,W b) {return a>b ? a:b;}
static inline W tri(const W *v) {return hi(hi(v[0],v[1]),v[2]);}
__declspec(dllexport) I box_scan(I D,I u,W *work,W *result,I hmax,W *weights,I width,W *grad) {
    if(D<8 || (D&1) || u<0 || u>=D/2 || hmax<5 || hmax>900) return -1;

    I n=D*D;
    W *f=work,*y=work+n,*z=work+(hmax+1)*n+(D+2)*D;
    I arg=0;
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
        W top=0; arg=0;
        for(I i=0;i<D;++i) {
            W *a=z+2*i*D,*b=a-(u+1)*D,*c=a-(D-u)*D,*d=a-n;
            W *out=y+i*D;
            for(I j=0;j<D;++j) {
                W p=hi(a[j],a[j+D])+hi(d[j],d[j+D]);
                if(width) p+=hi(b[j],hi(b[j+D],b[j+2*D]))+hi(c[j],hi(c[j+D],c[j+2*D]));
                else p+=hi(b[j+D],b[j+2*D])+hi(c[j],c[j+D]);
                p*=weights[i];
                out[j]=p;
                if(p>top){arg=i*D+j;top=p;}
            }
        }
        result[q++]=top;
        f=y;y+=n;
    }
    W *a=y,*b=y+n;
    for(I j=0;j<n;j++)a[j]=b[j]=0;
    for(I j=0;j<D;j++)grad[j]=0;
    a[arg]=1./f[arg];
    I lo[4]={0,u,D-u-width,D}, hi0[4]={0,u+width,D-u,D};
    for(I h=hmax;h>0;--h){
        for(I k=0;k<n;++k)if(a[k]!=0){
            I i=k/D,j=k%D;
            grad[i]+=a[k]*f[k];
            W v=a[k]*weights[i]; a[k]=0;
            for(I t=0;t<4;++t){
                W best=0; I at=-1;
                for(I r=2*i-hi0[t];r<=2*i+1-lo[t];r++)if(r>=0&&r<D){
                    for(I d=2*j-r-1;d<=2*j-r+1;d++)if(d>=0&&d<D){
                        I x=r*D+d;
                        W e=f[x-n];if(e>best){best=e;at=x;}
                    }
                }
                if(at>=0)b[at]+=v;
            }
        }
        f-=n; W *tmp=a;a=b;b=tmp;
    }
    return 0;
}
