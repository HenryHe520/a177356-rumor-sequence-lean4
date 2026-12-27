/* Optional, stop-aware driver. The arithmetic stays in fold_batches.c. */
#include "fold_batches.c"
typedef int (*check_fn)(void);
static check_fn ask_stop;
API void set_check(check_fn f){ask_stop=f;}
API U dense_chunks(U n,U jump,U words,U *a,U *to,U *used){
    U packet[BLOCK],lim=(n+1)/2,c=0,r=0,read=0,elapsed=0;
    for(U base=0;base<=lim;base+=64*words){
        U w=low(words,1+(lim-base)/64);
        for(U j=0;j<w;j++){
            if(!(j&((1u<<22)-1)) && ask_stop())return 0;
            U bits=a[j];
            while(bits){
                U y=base+64*j+__builtin_ctzll(bits);
                bits&=bits-1;
                if(y && y<=lim){
                    packet[r++]=y;
                    read++;
                    if(r==BLOCK){
                        c+=add(n,jump,packet,r,to);
                        r=0;
                        elapsed+=BLOCK*(jump+8);
                        if(elapsed>=(1ULL<<26)){
                            if(ask_stop())return 0;
                            elapsed=0;
                        }
                    }
                }
            }
        }
    }
    if(r)c+=add(n,jump,packet,r,to);
    *used=read;
    return c;
}
API U sparse_chunks(U n,U jump,U *src,U cnt,U *dst,U *table,unsigned bits){
    for(U j=0;j<cnt;j+=BLOCK){
        U a=low(cnt-j,BLOCK);
        for(U i=0;i<a;i++) dst[j+i]=src[j+i];
        U limit=(1ULL<<26)/a;
        for(U i=0;i<jump;i+=limit){
            if(ask_stop())return 0;
            advance(n+i,low(jump-i,limit),dst+j,a);
        }
    }
    return sparse(n+jump,0,dst,cnt,dst,table,bits);
}
