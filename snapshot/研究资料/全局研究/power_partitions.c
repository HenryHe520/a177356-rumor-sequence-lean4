/* Disjoint groups of positions 2,...,h-1. Each vector consists of the
   current positive carries in decreasing order. Zeros pad the right. */
typedef unsigned short W;
typedef struct { W a[16]; } Row;
typedef unsigned long long U;
__declspec(dllexport)
int advance_partition(int i, int n, const Row *in, Row *out, int cap,
                      U *counts, Row *witness) {
    int m=0;
    if(i<2||i>=65536)return -2;
    for(int r=0;r<n;++r) {
        const W *x=in[r].a;
        int p=-1,k=0;
        for(;k<16&&x[k];++k) {
            if(x[k]&1) {
                if(!(i&1)||p!=-1){p=-2;break;}
                p=k;
            }
        }
        if(p==-2||((i&1)&&p==-1))continue;
        if(k>=16)return -3;
        for(int j=(p>=0?p:0);j<=(p>=0?p:k);++j) {
            if(m>=cap)return -1;
            W *y=out[m].a;
            int size=k+(j==k);
            y[0]=(W)((i+x[j])/2);
            for(int l=0;l<j;++l)y[1+l]=x[l]>>1;
            for(int l=j+1;l<k;++l)y[l]=x[l]>>1;
            for(int l=size;l<16;++l)y[l]=0;
            if(counts[size]++==0)witness[size]=out[m];
            ++m;
        }
    }
    return m;
}
