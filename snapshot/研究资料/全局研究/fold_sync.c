/* All folded starts at the specified even layer. Distinct images are
   deduplicated every two layers. Only true equality of folded values counts.
   Values are represented by d/2 after the first even image. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t U;
typedef uint64_t W;
typedef struct {U y,src;} Row;
static inline U low(U a,U b){return a<b?a:b;}
static inline U step(U n,U y){
    /* m=2n,d=2y -> m+1,d' -> m+2,d''=2*newy */
    U u=low(4*y,2*n+3-4*y);
    return low(u,n+2-u);
}
static inline U source(U t,U y){
    return y%2 ? (t+3-y)/2 : y/2;
}
/* For late layers the number of surviving distinct values is small.
   Removing a duplicate always retains one starting value. */
API int sync(U t,U cap,Row *a,unsigned char *seen,U seen_size,W *out){
    if(t<4 || (t&1) || (cap&1) || cap<t+2 || cap>0xffffff00u || seen_size<t/4+2) return 2;
    U n=t/2+1, cnt=(t+4)/4;
    for(U j=0;j<cnt;j++) a[j]=(Row){j+1,source(t,j+1)};
    W work=t/2+1;
    U left=0,right=0,prev=0,when=0,at2=cnt==2 ? 2*n : 0;
    while(cnt>1 && n<cap/2) {
        work+=cnt;
        U newcnt=0;
        if(cnt==2){
            U x=a[0].y,y=a[1].y,end=cap/2,old=n;
            do {
                x=step(n,x);y=step(n,y);++n;
            } while (x!=y && n<end);
            work+=2*(W)(n-old-1);
            a[0].y=x;a[1].y=y;
            if(x==y) {
                left=a[0].src;right=a[1].src;prev=2;when=2*n;cnt=1;
            }
            break;
        }
        if(n/2+3<seen_size){
            for(U j=0;j<cnt;j++){
                U y=step(n,a[j].y);
                if(!seen[y]){
                    seen[y]=1;
                    a[newcnt++]=(Row){y,a[j].src};
                }
            }
            for(U j=0;j<newcnt;j++) seen[a[j].y]=0;
        } else {
            /* sparse regime, no approximation even at the cap */
            for(U j=0;j<cnt;j++){
                U y=step(n,a[j].y),k=0;
                for(;k<newcnt;k++) if(a[k].y==y) break;
                if(k==newcnt) a[newcnt++]=(Row){y,a[j].src};
            }
        }
        ++n;
        if(newcnt==2 && !at2)at2=2*n;
        /* At most two different old values produce the same new value. */
        if(newcnt==1) return 3;
        cnt=newcnt;
    }
    out[0]=2*n;out[1]=cnt;out[2]=2*a[0].y;out[3]=at2;out[4]=work;
    out[5]=left;out[6]=right;out[7]=prev;out[8]=when;
    return cnt>1;
}
API U replay(U t,U src,U m){
    U d=src;
    for(U k=t+1;k<=m;k++){
        U x=2*d;
        d=low(x,k+2-x);
    }
    return d;
}
