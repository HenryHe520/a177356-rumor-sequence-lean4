/* Exact map on even layers 2s.  All live sources with the same low
   orientation have the same next event. Concatenate their source lists.
   Each group has value 2y. Empty pointers are zero. */
#include <stdint.h>
typedef uint32_t U;
typedef struct {U y,first,last;} Group;
__declspec(dllexport) uint64_t event_graph(U N,U *where,U *next,U *edge,Group *live,U *peak) {
    U size=0,max=0;
    uint64_t work=0;
    for (U s=2;s<=N;++s) {
        work+=size;
        U keep=0;
        for(U i=0;i<size;++i) {
            Group g=live[i];
            U v=g.y*4;
            if(v>=2*s-1) v-=2*s-1;
            U y=v>=s ? v-s : v;
            if(y<=1) {
                // U=1 V=2 Z=3.  v=1 arrives at layer 2s-1.
                U val=4*s+(v==1 ? 1 : (y==1 ? 2 : 3));
                for(U a=g.first;a;a=next[a]) edge[a]=val;
            }
            else {
                U j=where[y];
                if(j<keep && live[j].y==y) {
                    next[live[j].last]=g.first;
                    live[j].last=g.last;
                } else {
                    where[y]=keep;
                    g.y=y;
                    live[keep++]=g;
                }
            }
        }
        live[keep++]=(Group){1,s,s};
        size=keep;
        if(keep>max) max=keep;
    }
    *peak=max;
    return work;
}
