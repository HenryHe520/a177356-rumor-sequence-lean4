/* Positive trajectories only. Keep the best partial word per state.
   All calls begin and end at even layers. No resets after true zeros. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t W;
typedef uint32_t U;
typedef struct { U r,s,level; } Path;
typedef struct { U t,s,j; } Event;
typedef struct { W active,launched,events,peak,work,through; } Stats;

/* level=3*j+min(2,c) where j is the number of completed segments
   containing >=2 mirrors, and c is the unfinished mirror count. */
static inline void observe(Path *p,U n,U r,Event *events,Stats *stat) {
    if (r==2 && !(n&1)) {
        if (p->r==1) {
            U j=p->level/3;
            if (p->level%3==2) {
                ++j;
                events[stat->events++] = (Event){n-1,p->s,j};
            }
            p->level=3*j;
        } else if (p->level%3!=2) ++p->level;
    }
    p->r=r;
}

static inline void scalar(Path *p,U first,U last,Event *events,Stats *stat) {
    for(U n=first+1; n<=last; ++n) {
        U r=2*p->r;
        if(r>=n) r-=n;
        if (!r) {p->r=0; break;}
        observe(p,n,r,events,stat);
    }
}

/* Vectorizable advance. The minimum catches every contact as well as
   a zero. Any flagged path is replayed one physical layer at a time. */
static void advance(U *restrict x,U *restrict lo,U count,U first,U last) {
    for(U n=first+1;n<=last;++n) {
        for(U i=0;i<count;i++) {
            U a=2*x[i], b=a-n;
            U r=a<b?a:b;
            x[i]=r;
            lo[i]=r<lo[i]?r:lo[i];
        }
    }
}

static inline U hash(U r) {
    r^=r>>16;
    r*=0x7feb352dU;
    r^=r>>15;
    r*=0x846ca68bU;
    return r^(r>>16);
}

static inline U seed_at(const U *seeds,U j) {
    return seeds ? seeds[j] : 27+16*(j/2)+4*(j&1);
}

API int scan(U start,U stop,U batch,const U *seeds,U total,
             Path *paths,U cap,U *x,U *lo,U *slot,U mask,
             Event *events,U ecap,Stats *stat) {
    if(start%2 || stop%2 || start>stop || stop>=2147483648U ||
       batch%2 || batch==0 || batch>4096 || stat->through!=start) return 1;
    U count=(U)stat->active, j=(U)stat->launched;
    U first=start;
    while(first<stop) {
        U last=first+batch;
        if(last>stop) last=stop;
        if(count+batch/2+1>=cap || cap>mask/2) return 2;
        U k=j;
        while(k<total && seed_at(seeds,k)<last) ++k;
        /* A conservative guard even when every step were to be marked. */
        if(stat->events+(W)(count+k-j)*(last-first)/2>=ecap) return 3;
        for(U i=0;i<count;i++) {
            x[i]=paths[i].r;
            lo[i]=~0U;
        }
        advance(x,lo,count,first,last);
        stat->work+=(W)count*(last-first);
        for(U i=0;i<count;i++) {
            if(lo[i]<=2) {
                scalar(paths+i,first,last,events,stat);
                if(paths[i].r!=x[i]) return 4;
            } else paths[i].r=x[i];
        }
        for(;j<k;j++) {
            U s=seed_at(seeds,j);
            if(s<=first || (s%16!=11 && s%16!=15)) return 5;
            Path *p=paths+count++;
            *p=(Path){2,s,0};
            scalar(p,s+1,last,events,stat);
            stat->work+=last-s-1;
        }
        U next=0;
        for(U i=0;i<count;i++) {
            Path p=paths[i];
            if(!p.r) continue;
            U pos=hash(p.r)&mask;
            while(slot[pos] && paths[slot[pos]-1].r!=p.r) pos=(pos+1)&mask;
            if(!slot[pos]) {
                x[next]=pos;
                paths[next++]=p;
                slot[pos]=next;
            } else {
                Path *b=paths+slot[pos]-1;
                if (p.level>b->level || (p.level==b->level && p.s<b->s)) *b=p;
            }
        }
        for(U i=0;i<next;i++) slot[x[i]]=0;
        count=next;
        if(stat->peak<count) stat->peak=count;
        first=last;
    }
    stat->active=count;
    stat->launched=j;
    stat->through=first;
    return 0;
}
