/* Minimum sum over concatenated power-of-two windows.
   Costs are the full number of compatible h-bit histories at each endpoint.
   Buffers of length 2^h are supplied by the caller. */
#include <stdint.h>

__declspec(dllexport) uint64_t minimum(uint32_t h, uint32_t turns,
     uint32_t *w, uint32_t *counts, uint64_t *best, uint64_t *next,
     uint64_t *stats){
    const uint32_t n=1u<<h, mask=n-1;
    const uint64_t inf=(uint64_t)1<<60;
    w[0]=0;
    for(uint32_t j=0;j<h;j++){
        for(uint32_t i=0;i<(1u<<j);i++)
            w[(1u<<j)+i]=(w[i]+(j<<j))&mask;
    }
    for(uint32_t x=0;x<n;x++){
        counts[x]=0;
        best[x]=inf;
    }
    for(uint32_t x=0;x<n;x++)
        best[w[x]]=0;
    uint64_t lower=0,maxcost=0,uniq=0;
    for(uint32_t t=0;t<turns;t++){
        for(uint32_t s=1;s<=n;s++){
            for(uint32_t x=0;x<n;x++){
                counts[x]=0;
                next[x]=inf;
            }
            for(uint32_t x=0;x<n;x++)
                counts[(w[x]-s*x)&mask]++;
            for(uint32_t x=0;x<n;x++){
                if(best[x]==inf)continue;
                const uint32_t u=(2*x)&mask, v=(2*x-s)&mask;
                if(best[x]<next[u])next[u]=best[x];
                if(best[x]<next[v])next[v]=best[x];
            }
            uint32_t local=n;
            for(uint32_t x=0;x<n;x++){
                if(next[x]==inf)continue;
                uint32_t p=counts[x];
                if(!p) return inf;
                if(p<local)local=p;
                if(p>maxcost)maxcost=p;
                next[x]+=p;
            }
            if(!t){lower+=local;uniq+=local==1;}
            uint64_t *tmp=best;best=next;next=tmp;
        }
        uint64_t res=inf;
        for(uint32_t i=0;i<n;i++)if(best[i]<res)res=best[i];
        stats[t+3]=res;
    }
    stats[0]=lower;stats[1]=uniq;stats[2]=maxcost;
    return stats[turns+2];
}
