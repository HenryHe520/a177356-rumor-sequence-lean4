#include "visit_moments.c"
void visit_lags(const U *s,const U *mask,const U *r,unsigned h,U size,int sample,U init,U *out){
    Z S=load_limbs(s),R=load_limbs(r),M=load_limbs(mask);
    unsigned t[4096];
    U *counts=out,*products=out+h,*lags=out+2*h;
    for(U k=0;k<size;k++){
        Z a=k;
        if(sample){
            do{
                a=0;
                for(unsigned i=0;i<WIDTH/64;i++)a |= (Z)draw(&init)<<(64*i);
                a &= M;
            }while(a>=S);
        }
        Z z=a+1;
        Z d=(z<S+2-z?z:S+2-z);
        unsigned v=0;
        for(unsigned j=0;j<h;j++){
            Z test=2*d,other=S+(j+3)-test;
            d= test<other ? test:other;
            if(d<=R) t[v++]=j;
        }
        for(unsigned i=0;i<v;i++){
            counts[t[i]]++;
            products[t[i]]+=v;
            for(unsigned j=i+1;j<v;j++)lags[t[j]-t[i]]++;
        }
    }
}
