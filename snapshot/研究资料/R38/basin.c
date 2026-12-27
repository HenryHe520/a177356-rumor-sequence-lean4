#include <stdint.h>
typedef uint32_t U;
typedef struct {U z, mass, old, unit;} G;
/* Advance all earlier odd starts to u, keeping distinct positive images. */
__declspec(dllexport) U older(U u,U *a,U *slot){
    U size=0;
    for(U m=5;m<=u;m++){
        U k=0;
        for(U i=0;i<size;i++){
            U z=2*a[i];
            if(z>=m)z-=m;
            if(z && !slot[z]){slot[z]=1;a[k++]=z;}
        }
        if(m<u && (m&1) && !slot[1]){slot[1]=1;a[k++]=1;}
        for(U i=0;i<k;i++)slot[a[i]]=0;
        size=k;
    }
    return size;
}
/* "old" counts distinct states at u. mass counts all starts in 1..u-1.
   The unique unit group tracks exactly its reverse fibre at layer u. */
__declspec(dllexport) U profile(U u,U *old,U count,U *slot,G *a,U *times,U num,U *out){
    U size=u-1,idx=0,when=0;
    for(U i=0;i<size;i++)a[i]=(G){i+1,1,0,i==0};
    for(U j=0;j<count;j++)a[old[j]-1].old=1;
    for(U m=u;m<=times[num-1];m++){
        if(m>u){
            U k=0;
            for(U i=0;i<size;i++){
                G p=a[i];
                U z=2*p.z;
                if(z>=m)z-=m;
                if(!z){
                    if(p.unit)return 1;
                    if(p.old)when=m;
                    continue;
                }
                if(slot[z]){
                    G *b=a+slot[z]-1;
                    b->mass+=p.mass;b->old+=p.old;b->unit+=p.unit;
                }else{
                    p.z=z;a[k]=p;slot[z]=++k;
                }
            }
            for(U i=0;i<k;i++)slot[a[i].z]=0;
            size=k;
        }
        if(m==times[idx]){
            U *p=out+8*idx++;
            p[0]=m;p[1]=size;p[7]=when;
            for(U i=0;i<size;i++){
                G g=a[i];p[2]+=g.old>0;p[3]+=g.mass;
                if(g.unit){p[4]=g.z;p[5]=g.mass;p[6]=g.old;}
            }
        }
    }
    return idx==num?0:2;
}

/* Distinct targets have disjoint inverse sets, so no hash table is needed. */
__declspec(dllexport) U reverse_count(U u,U m,U r,U *a,U *b){
    U n=1;a[0]=r;
    for(;m>u;m--){
        U k=0;
        for(U j=0;j<n;j++){
            U z=a[j];
            if(!(z&1))b[k++]=z/2;
            if(!((z+m)&1) && z+2<m)b[k++]=(z+m)/2;
        }
        U *p=a;a=b;b=p;n=k;
    }
    return n;
}
