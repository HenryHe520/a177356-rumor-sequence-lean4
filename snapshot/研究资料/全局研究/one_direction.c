/* Direct parity inversion of true low endpoints. No subset-sum table. */
typedef unsigned long long U;
typedef unsigned __int128 W;
#define API __declspec(dllexport)
#define CAP 8192
static int walk(W t,unsigned j,W z,W *a,W *b) {
    W m=t+j;
    if((z+m)&1)return 0;
    a[0]=(z+m)>>1;
    int c=1;
    for(unsigned i=j-1;i>0 && c;--i) {
        m=t+i;
        if(m&1){
            for(int l=0;l<c;l++)a[l]=(a[l]+((a[l]&1)?m:0))>>1;
        } else {
            int d=0;
            for(int l=0;l<c;l++)if(!(a[l]&1)){
                if(d+2>CAP)return -1;
                b[d++]=a[l]>>1;
                b[d++]=(a[l]+m)>>1;
            }
            W *p=a;a=b;b=p;c=d;
        }
    }
    return c;
}
API int single(unsigned h,U n,U *input,int *out){
    W a[CAP],b[CAP];
    if(h>122)return -1;
    for(U i=0;i<n;i++){
        W t=((W)16<<h)+((input[i*2]|((W)input[i*2+1]<<64))&(((W)1<<h)-1));
        for(unsigned g=0;g<=h;g++){
            int y=g?walk(t,g,1,a,b):1;
            int u=g<h?walk(t,g+1,2,a,b):0;
            if(y<0||u<0)return -2;
            int c=y+u;
            for(unsigned j=g+2;c && j<=h;j++){
                int r=walk(t,j,(W)1<<(j-g),a,b);
                if(r<0)return -3;
                if(r)c=0;
            }
            out[i*(h+1)+g]=c;
        }
    }
    return 1;
}
