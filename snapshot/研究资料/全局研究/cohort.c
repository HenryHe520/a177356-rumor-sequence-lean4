/* Full counts of the six possibilities on actual trajectories.
   A step goes from the even layer 2(n-1) to 2n. Width limit: 2n <= 2^31.
   No resetting, no score-based pruning. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t U;
typedef uint64_t W;
typedef struct { U y, mass[6], seed[6]; } Group;
typedef struct { U n,used,launched,dead[6],witness[6],last,second,at,events; W work; } Info;
typedef struct { U layer,amount,seed; } Hit;

static inline void combine(Group *g,U k,U count,U s) {
    if (!count) return;
    if (!g->mass[k] || g->seed[k]>s) g->seed[k]=s;
    g->mass[k]+=count;
}

static inline void update(Group *g,U first,U end,Info *stat,Hit *hits) {
    U y=g->y;
    for(U n=first+1;n<=end;n++) {
        U a=4*y;
        U u=(a>=2*n-1)?a-(2*n-1):a;
        y=(u>=n)?u-n:u;
        if(y>1) continue;
        if(!y) {
            for(U k=0;k<6;k++) if(g->mass[k]){
                stat->dead[k]+=g->mass[k];
                stat->witness[k]=g->seed[k];
            }
            if (stat->last<2*n) stat->last=2*n;
            break;
        }
        if (u==1) {
            if (g->mass[5]) {
                stat->second=g->seed[5];
                stat->at=2*n-1;
                break;
            }
            if (g->mass[2])
                hits[stat->events++]=(Hit){2*n-1,g->mass[2],g->seed[2]};
            combine(g,0,g->mass[1],g->seed[1]);
            combine(g,3,g->mass[2],g->seed[2]);
            combine(g,3,g->mass[4],g->seed[4]);
            g->mass[1]=g->mass[2]=g->mass[4]=0;
            g->seed[1]=g->seed[2]=g->seed[4]=0;
        } else {
            for(U k=0;k<=3;k+=3) {
                combine(g,k+2,g->mass[k+1],g->seed[k+1]);
                g->mass[k+1]=g->mass[k];
                g->seed[k+1]=g->seed[k];
                g->mass[k]=g->seed[k]=0;
            }
        }
    }
    g->y=y;
}

static inline U minU(U x,U y){return x<y?x:y;}

static void fast(U *restrict ys,U *restrict mins,U size,U first,U end) {
    for(U n=first+1;n<=end;n++) {
        for(U i=0;i<size;i++) {
            U a=4*ys[i];
            U u=minU(a,a-(2*n-1));
            U y=minU(u,u-n);
            ys[i]=y;
            mins[i]=minU(mins[i],y);
        }
    }
}

API int cohort(Info *stat,Group *a,U cap,U *ys,U *mins,U *lookup,U mask,
               Hit *hits,U hcap,U limit,U stop,U block,U mask8) {
    if (stop>1073741824U || stop<=stat->n || (limit&15) ||
         2*cap>=mask || !block || block>512) return 1;
    stat->events=0;
    U size=stat->used;
    U first=stat->n;
    while(first<stop) {
        U end=minU(first+block,stop);
        if(size+block>=cap || (W)stat->events+(W)(size+block)*block>=hcap) return 2;
        for(U i=0;i<size;i++){ys[i]=a[i].y; mins[i]=~0U;}
        fast(ys,mins,size,first,end);
        stat->work+=(W)(end-first)*size;
        for(U i=0;i<size;i++) {
            if(mins[i]>1) a[i].y=ys[i];
            else {
                update(a+i,first,end,stat,hits);
                if(stat->second) return 6;
                if(a[i].y!=ys[i]) return 3;
            }
        }
        if(2*first<limit) {
            for(U n=first+1;n<=end && 2*n<=limit;n++) {
                if(!(mask8 & (1U<<(n%8)))) continue;
                ++stat->launched;
                Group *g=a+size++;
                *g=(Group){1,{1},{2*n-1}};
                update(g,n,end,stat,hits);
                if(stat->second) return 6;
                stat->work+=end-n;
            }
        }
        U keep=0;
        for(U i=0;i<size;i++) {
            U y=a[i].y;
            if(!y) continue;
            U pos=((y^(y>>15))*2654435761U)&mask;
            while(lookup[pos] && a[lookup[pos]-1].y!=y) pos=(pos+1)&mask;
            if (lookup[pos]) {
                Group *g=a+lookup[pos]-1;
                for(U k=0;k<6;k++) combine(g,k,a[i].mass[k],a[i].seed[k]);
            } else {
                if(i!=keep) a[keep]=a[i];
                ys[keep]=pos;
                lookup[pos]=++keep;
            }
        }
        for(U i=0;i<keep;i++)lookup[ys[i]]=0;
        first=end;
        size=keep;
    }
    stat->used=size;
    stat->n=first;
    return 0;
}
