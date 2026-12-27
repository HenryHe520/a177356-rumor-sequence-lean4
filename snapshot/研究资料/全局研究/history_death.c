/* Same formal reverse map as history_sample.c. Store last positive level
   and its size only if the next lifted class has no history. */
#include "history_sample.c"
API int last_positive(I rows,I h,I cap,const U *layers,const U *values,
                U *scratch,I *out){
    if(!h||h>4096||!cap) return -2;
    const int n=(h+63)/64;
    U level[64];
    for(I t=0;t<rows;t++){
        U *a=scratch,*b=scratch+cap*n;
        for(int k=0;k<n;k++){
            level[k]=layers[t*n+k];
            a[k]=values[t*n+k];
        }
        I size=1;
        out[2*t]=h;
        out[2*t+1]=0;
        for(I j=0;j<h;j++){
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
            if(!count){
                out[2*t]=j;
                out[2*t+1]=size;
                break;
            }
            size=count;
            U *tmp=a;a=b;b=tmp;
            for(I k=0;k<len;k++) if(level[k]--!=0) break;
        }
    }
    return 0;
}
