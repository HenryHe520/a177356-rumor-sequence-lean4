/* Exact bit sets, indexed by the terminal congruence mask.
   Include the earlier scalar and block recurrences and pause handler. */
#include "fold_chunks.c"

typedef uint32_t Id;
typedef struct {
    U n,lim,span,jump,nwords,length;
    U *data;
    Id *rank;
    U packet[BLOCK],count,written,checked,work;
} Packed;

static int output(Packed *p){
    if(p->count==0) return 1;
    U cap=(1ULL<<26)/p->count;
    for(U i=0;i<p->jump;i+=cap){
        U stepcount=low(cap,p->jump-i);
        advance(p->n+i,stepcount,p->packet,p->count);
        p->work+=stepcount*p->count;
        if(p->work>=(1ULL<<26)){
            if(ask_stop()) return 0;
            p->work=0;
        }
    }
    p->checked+=p->count;
    for(U i=0;i<p->count;i++){
        U y=p->packet[i];
        if(!y || y>p->lim)return -1;
        U pos=p->rank[y&(p->span-1)];
        if(pos>=p->length)return -2;
        U slot=(y/p->span)*p->length+pos;
        if((slot>>6)>=p->nwords)return -3;
        U mask=(U)1<<(slot&63),*a=p->data+(slot>>6);
        p->written+=!(*a&mask);
        *a|=mask;
    }
    p->count=0;
    return 1;
}

static inline int put(Packed *p,U y){
    p->packet[p->count++]=y;
    return p->count==BLOCK?output(p):1;
}

API U mask_table(U h,U *a,Id *rank,Id *position){
    U j=0;
    for(U i=0;i<(1ULL<<(h-1));i++){
        if((a[i>>6]>>(i&63))&1){
            position[j]=(Id)i;
            rank[i]=(Id)(j++);
        }else rank[i]=(Id)-1;
    }
    return j;
}

/* The starting layer is 2^(k+l+1)-k. End of the two-sided
   window is 2^(k+l+1)+l. v runs through supp c_k, u through supp p_l.
   Because 2y is at most 2^(k+l)+l/2+1, one extra lift is included. */
API int product_jump(Packed *p,U k,U l,U *v,U nv,U *u,U nu){
    U lim=(p->n+1)/2,mask=((U)1<<(k+l))-1;
    for(U a=0;a<nv;a++){
        for(U b=0;b<nu;b++){
            U w=((v[a]<<l)-u[b])&mask;
            if(w&1)return -5;
            for(U y=w>>1;y<=lim;y+=(mask+1)/2){
                if(!y)continue;
                int r=put(p,y);
                if(r!=1)return r;
            }
        }
    }
    return output(p);
}

/* Non-NULL list asks for an unpacking alone, without any step. */
API int packed_jump(Packed *p,U *src,U words,U span,U length,Id *position,U *list,U capacity){
    for(U j=0;j<words;j++){
        if(!(j&((1U<<22)-1)) && ask_stop())return 0;
        U active=src[j];
        while(active){
            U slot=64*j+__builtin_ctzll(active);
            active&=active-1;
            U y=span*(slot/length)+position[slot%length];
            if(!y || y>(p->n+1)/2)return -6;
            if(list){
                if(p->checked>=capacity)return -7;
                list[p->checked++]=y;
            }else{
                int r=put(p,y);
                if(r!=1)return r;
            }
        }
    }
    return output(p);
}
