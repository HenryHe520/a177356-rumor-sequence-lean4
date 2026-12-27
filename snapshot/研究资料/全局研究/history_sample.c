/* Count preimages of random low-bit terminal layer/value pairs. Rows are
   independent words of limbs in little-endian order. No sampling in C. */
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

/* h<=4096, cap bounds the allocated list. Negative return means that
   a larger capacity is required. out[t,j] is P at depth 2^j. */
API int sample(I rows,I h,I cap,const U *layers,const U *values,
               U *scratch,I *out,I stride){
    if(!h||h>4096||!cap) return -2;
    const I n=(h+63)/64;
    U level[64];
    for(I t=0;t<rows;t++){
        U *a=scratch,*b=scratch+cap*n;
        for(I k=0;k<n;k++){
            level[k]=layers[t*n+k];
            a[k]=values[t*n+k];
        }
        I size=1,next=1,idx=0;
        for(I j=0;j<h && size;j++){
            I len=(h-j+63)/64, len2=(h-j+62)/64,count=0;
            for(I k=0;k<size;k++){
                U *x=a+k*len;
                I bit=(I)(x[0]&1);
                if(!(level[0]&1)&&bit) continue;
                I nchild=(level[0]&1)?1:2;
                if(count+nchild>cap) return -1;
                for(I u=0;u<nchild;u++){
                    child(x,level,b+count*len2,len,bit+u);
                    count++;
                }
            }
            size=count;
            U *tmp=a;a=b;b=tmp;
            if(j+1==next){
                if(idx>=stride) return -3;
                out[t*stride+idx++]=size;
                next*=2;
            }
            for(I k=0;k<len;k++) if(level[k]--!=0) break;
        }
    }
    return 0;
}
