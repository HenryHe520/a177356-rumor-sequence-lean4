/* Distinct true images, coloured by membership in a stream of new orbits.
   No restart at a zero. Labels of merged coloured images retain one witness.
   Callers supply zeroed workspace, capacity cap+1; slots can be reused. */
#include <stdint.h>
typedef uint32_t U;
typedef uint64_t W;
typedef struct {U x, seed, mass;} Group;
typedef struct {U x, born;} Anchor;
enum {FINAL, DIRECT, JOIN, ACTIVE, NCLASS, NANCHOR, BORN, SEED, TARGET, STEPS, WIDTH, AREA, NADD, CROSS, DEATH};
#define EXPORT __declspec(dllexport)
static inline U step(U x,U n) {U y=x+x; return y>=n ? y-n : y;}

EXPORT int cover(U t, U cap, U gap, U phase, U low, int32_t *slot,
                 Group *g, Anchor *a, W *out) {
    if (t<4 || t>cap || cap>=0x7fffffffu || gap==0 || phase>=gap || low>t) return 2;
    for(U i=0;i<=DEATH;++i) out[i]=0;
    U ng=t, na=0, n=t, live=t;
    for(U i=0;i<ng;++i) g[i]=(Group){i+1,i+1,1};
    if(t%gap==phase) {
        U r = low ? low : t;
        g[r-1]=g[--ng];
        --live;
        a[na++]=(Anchor){r,t};
        out[NADD]=out[JOIN]=1;
    }
    out[WIDTH]=na;
    while (n<cap && ng) {
        ++n;
        out[STEPS]+=ng;
        out[AREA]+=na;
        U count=0;
        for(U i=0;i<na;++i) {
            U x=step(a[i].x,n);
            if (!x) {++out[DEATH]; continue;}
            if (slot[x]) {++out[CROSS];continue;}
            slot[x]=-(int32_t)a[i].born;
            a[count++]=(Anchor){x,a[i].born};
        }
        if(n%gap==phase) {
            ++out[NADD];
            U r=low ? low : n;
            if(!slot[r]) {
                slot[r]=-(int32_t)n;
                a[count++]=(Anchor){r,n};
            } else ++out[CROSS];
        }
        na=count;
        if (count>out[WIDTH]) out[WIDTH]=count;
        count=0;
        for(U i=0;i<ng;++i) {
            Group h=g[i];
            U x=step(h.x,n);
            int32_t j=slot[x];
            if (!x || j<0) {
                live-=h.mass;
                out[SEED]=h.seed;
                out[TARGET]=x;
                out[BORN]=(U)(-j);
                out[x ? JOIN : DIRECT]+=h.mass;
            } else if (j) {
                g[j-1].mass+=h.mass;
            } else {
                g[count++]=(Group){x,h.seed,h.mass};
                slot[x]=count;
            }
        }
        ng=count;
        for(U i=0;i<na;++i) slot[a[i].x]=0;
        for(U i=0;i<ng;++i) slot[g[i].x]=0;
    }
    out[FINAL]=n;
    out[ACTIVE]=live;
    out[NCLASS]=ng;
    out[NANCHOR]=na;
    if(ng) {
        out[SEED]=g[0].seed; out[TARGET]=g[0].x; out[BORN]=0;
    }
    return ng!=0;
}
