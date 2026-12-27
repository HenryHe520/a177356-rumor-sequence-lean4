#include <stdint.h>
typedef uint32_t U;
typedef uint64_t W;
typedef struct {U z,w;} G;
/* Every smaller start is already absorbed or has a strict state at T.
   Optionally launch just the two exceptional targets at each earlier M. */
__declspec(dllexport) U sweep(U n,U stop,U mode,U *slot,G *g,W *out){
    U last=n*2048-11, size=0, ref=1;
    U start=mode ? 4*2048 : last;
    if(!mode)for(U i=1;i<last;i++)g[size++]=(G){i,1};
    for(U m=start;m<=stop;m++){
        U k=0;
        if(!mode && m==start)continue;
        if(mode && m<=n*2048 && !(m%2048)){
            /* Launch with value at previous layer chosen to give M-6 or M-510. */
            g[size++]=(G){(m-6)/2,1};
            g[size++]=(G){(m-510)/2,1};
        }
        if(m==735977)ref=1;
        if(m>735977){
            if(!mode && m==start+1){
                for(U j=735978;j<m;j++){
                    ref*=2;if(ref>=j)ref-=j;
                }
            }
            ref*=2;if(ref>=m)ref-=m;
            if(!ref)return 1;
            if(m==5061760 && ref!=2)return 2;
        }
        for(U i=0;i<size;i++){
            G p=g[i];U z=2*p.z;
            if(z>=m)z-=m;
            if(!z){out[0]+=p.w;out[1]=m;continue;}
            if(m>=735977 && z==ref){out[2]+=p.w;out[3]=m;continue;}
            if(slot[z])g[slot[z]-1].w+=p.w;
            else {g[k]=(G){z,p.w};slot[z]=++k;}
        }
        for(U i=0;i<k;i++)slot[g[i].z]=0;
        size=k;
        if(m==n*2048)out[4]=size;
        if(m==2*n*2048)out[5]=size;
        if(m==5061760)out[6]=size;
        if(!size && m>=n*2048){out[7]=m;break;}
    }
    out[8]=size;
    for(U i=0;i<size;i++)out[9]+=g[i].w;
    return 0;
}
/* Verify the special reference from its seed to the last eight steps. */
__declspec(dllexport) U replay(U u,U m,U end,U expected){
    U z=1;
    for(U i=u+1;i<end;i++){
        z*=2;if(z>=i)z-=i;
        if(i==m && z!=2)return 1;
        if(!z)return 2;
        if(i+8==end && z!=expected)return 3;
    }
    return 2*z==end?0:4;
}
