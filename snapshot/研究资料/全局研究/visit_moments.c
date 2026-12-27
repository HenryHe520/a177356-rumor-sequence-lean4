/* Exact folded recurrence, including every visit from step 1 onward.
   base 2^64 little-endian inputs. The sampler accepts a uniform integer
   from [0,S) and adds one. The counter also compares with the full range. */
typedef unsigned long long U;
typedef unsigned _BitInt(WIDTH) Z;
static U draw(U *s) {
    U x=*s;
    x ^= x>>12; x ^= x<<25; x ^= x>>27;
    *s = x;
    return x*2685821657736338717ULL;
}
static Z load_limbs(const U *p){
    Z q=0;
    for(unsigned i=0;i<WIDTH/64;i++)q |= (Z)p[i]<<(64*i);
    return q;
}
void moments(const U *s,const U *mask,const U *r,unsigned h,U size,int sample,U init,U *out){
    const Z S=load_limbs(s),R=load_limbs(r),M=load_limbs(mask);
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
        U H=0,V=0;
        for(unsigned j=1;j<=h;j++){
            Z test=2*d,other=S+(j+2)-test;
            H += (other<=R);
            d= test<other ? test:other;
            V += (d<=R);
        }
        out[0]+=H;out[1]+=V;out[2]+=H*H;out[3]+=H*V;out[4]+=V*V;
    }
}
