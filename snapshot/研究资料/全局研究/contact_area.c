/* Adapted from history_sample.c: keep the sum of all successive population
   sizes, their maximum and their last value, always using terminal residue 0. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef unsigned int I;

static void child(const U *x,const U *s,U *y,I len,int use){
    U carry=0,prior=0;
    for(I k=0;k<len;k++){
        U a=x[k],b=use?s[k]:0;
        U sum=a+b;
        U w=sum+carry;
        carry=(sum<a)|(w<sum);
        if(k) y[k-1]=(prior>>1)|(w<<63);
        prior=w;
    }
    y[len-1]=(prior>>1)|(carry<<63);
}

API int area(I rows,I h,I cap,const U *layers,U *scratch,U *out){
    if(!h||h>4096||!cap) return -2;
    const I n=(h+63)/64;
    U level[64];
    for(I t=0;t<rows;t++){
        U *a=scratch,*b=scratch+cap*n;
        for(I k=0;k<n;k++){
            level[k]=layers[t*n+k];
            a[k]=0;
        }
        I size=1, peak=1; U total=0;
        for(I j=0;j<h && size;j++){
            I len=(h-j+63)/64, len2=(h-j+62)/64,count=0;
            for(I k=0;k<size;k++){
                U *x=a+k*len;
                I bit=(I)(x[0]&1);
                if(!(level[0]&1)&&bit) continue;
                I nchild=(level[0]&1)?1:2;
                if(count+nchild>cap) return -1;
                for(I u=0;u<nchild;u++){
                    if(len2) child(x,level,b+count*len2,len,bit+u);
                    count++;
                }
            }
            size=count;
            U *tmp=a;a=b;b=tmp;
            if(peak<size)peak=size;
            total+=size;
            for(I k=0;k<len;k++) if(level[k]--!=0) break;
        }
        out[3*t]=total; out[3*t+1]=size; out[3*t+2]=peak;
    }
    return 0;
}
