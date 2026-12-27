/* Read a contiguous piece of an indexed bitmap, keeping global word numbers.
   The destination and its exact-rank table remain shared between all pieces. */
#include "fold_packed.c"
API int packed_piece(Packed *p,U *src,U first,U words,U span,U length,Id *position,
                     U *list,U capacity) {
    for(U j=0;j<words;j++){
        if(!(j&((1U<<19)-1)) && ask_stop())return 0;
        U active=src[j];
        while(active){
            U slot=64*(first+j)+__builtin_ctzll(active);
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
