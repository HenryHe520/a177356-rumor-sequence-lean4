/* One-layer ordinary inverse, independent of the folded and word routines. */
typedef unsigned long long U;
#define API __declspec(dllexport)
API U backstep(U s,U *x,U c,U *y,U cap){
    U k=0;
    for(U j=0;j<c;j++){
        U z=x[j];
        if(!(z&1)){
            if(k==cap)return cap+1;
            y[k++]=z/2;
        }
        if(!((z+s)&1) && z+s<2*(s-1)){
            if(k==cap)return cap+1;
            y[k++]=(z+s)/2;
        }
    }
    return k;
}
API void march(U t,U R,U *a,U *b,U *f,U count){
    for(U j=0;j<count;j++){b[j]=a[j];f[j]=0;}
    for(U i=t+1;i<=R;i++){
        for(U j=0;j<count;j++){
            U z=2*b[j];
            f[j]=(z==i?i:f[j]);
            b[j]=z<i?z:z-i;
        }
    }
}
