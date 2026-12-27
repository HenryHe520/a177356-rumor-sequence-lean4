/* Folded synchronization, dense bit sets followed by exact sparse lists.
   At even layer 2*n the unsigned coordinate y represents d=2*y. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
static inline U low(U a,U b){return a<b?a:b;}
static inline U step(U n,U y){
    U u=low(4*y,2*n+3-4*y);
    return low(u,n+2-u);
}
#define BLOCK 1024
static void advance(U n,U length,U *x,U count){
    /* Work on an L1-sized packet for the entire interval. */
    for(U j=0;j<count;j+=BLOCK){
        U a=low(count-j,BLOCK);
        U *p=x+j;
        if(a<=4){
            for(U i=0;i<a;i++){
                U y=p[i];
                for(U t=n;t<n+length;t++) y=step(t,y);
                p[i]=y;
            }
        }else{
            for(U t=n;t<n+length;t++){
                for(U i=0;i<a;i++) p[i]=step(t,p[i]);
            }
        }
    }
}
static U add(U n,U jump,U *packet,U a,U *to){
    U c=0;
    advance(n,jump,packet,a);
    for(U i=0;i<a;i++){
        U y=packet[i];
        U mask=(U)1<<(y&63),*z=to+(y>>6);
        c+=!(*z&mask);
        *z|=mask;
    }
    return c;
}
/* Initial mask of y mod 2^(h-1), with 2*y + F_s(x)=0 mod 2^h. */
API void initial(U s,U h,U *a,U *b){
    U period=(U)1<<(h-1), len=period/64;
    a[0]=1;
    for(U i=0;i<h;i++){
        U val=i ? ((s-i)<<(i-1)) : s/2;
        U d=(val&(period-1))>>6;
        unsigned r=(unsigned)val&63;
        for(U j=0;j<len;j++){
            U k=(j+d)&(len-1);
            U z=a[k]>>r;
            if(r) z|=a[(k+1)&(len-1)]<<(64-r);
            b[j]=a[j]|z;
        }
        U *tmp=a;a=b;b=tmp;
    }
    /* h even, so result lies in caller's first buffer. */
}
API U dense(U n,U jump,U words,U *a,U *to,U *used){
    U packet[BLOCK],lim=(n+1)/2,c=0,r=0,read=0;
    for(U base=0;base<=lim;base+=64*words){
        U w=low(words,1+(lim-base)/64);
        for(U j=0;j<w;j++){
            U bits=a[j];
            while(bits){
                U y=base+64*j+__builtin_ctzll(bits);
                bits&=bits-1;
                if(y && y<=lim) {
                    packet[r++]=y;
                    read++;
                    if(r==BLOCK){
                        c+=add(n,jump,packet,r,to);
                        r=0;
                    }
                }
            }
        }
    }
    if(r)c+=add(n,jump,packet,r,to);
    *used=read;
    return c;
}
API U unpack(U words,U *a,U *b,U capacity){
    U k=0;
    for(U i=0;i<words;i++){
        U x=a[i];
        while(x){
            if(k==capacity) return capacity+1;
            b[k++]=64*i+__builtin_ctzll(x);
            x&=x-1;
        }
    }
    return k;
}
/* No hash collision is discarded. Table has >= twice as many slots as inputs. */
API U sparse(U n,U jump,U *src,U cnt,U *dst,U *table,unsigned bits){
    for(U i=0;i<cnt;i++) dst[i]=src[i];
    advance(n,jump,dst,cnt);
    U k=0,mask=((U)1<<bits)-1;
    for(U i=0;i<cnt;i++){
        U y=dst[i],slot=(y*11400714819323198485ULL)>>(64-bits);
        while(table[slot] && table[slot]!=y)slot=(slot+1)&mask;
        if(!table[slot]){ table[slot]=y;dst[k++]=y; }
    }
    return k;
}
API U replay(U m,U d,U end){
    for(U i=m+1;i<=end;i++){
        U a=d+d;
        d=low(a,i+2-a);
    }
    return d;
}
/* Absorbing, no resetting when a zero occurs. */
API U first_zero(U m,U x,U end){
    if(!x)return m;
    for(U i=m+1;i<=end;i++){
        U a=2*x;
        x=(a>=i?a-i:a);
        if(!x)return i;
    }
    return 0;
}
