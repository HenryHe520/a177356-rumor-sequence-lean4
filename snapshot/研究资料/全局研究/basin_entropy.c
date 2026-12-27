/* Numerical exploration of min-cost and tilted languages. The rigorous
   finite certificate, where used, is checked separately with integers. */
#include <stdint.h>

typedef uint32_t u;
typedef uint64_t ll;

__declspec(dllexport) int language(u h,u cycles,u type,u all,
  u *w,u *m,u *cost,double *a,double *b,double *sums,ll *stats){
    const u p=(1u<<h),mask=p-1;
    w[0]=0;
    for(u j=0;j<h;j++) for(u x=0;x<(1u<<j);x++)
        w[(1u<<j)+x]=(w[x]+(j<<j))&mask;
    for(u x=0;x<p;x++)a[x]=1./p;
    ll lo=0,steps=0,words=0;
    for(u cycle=0;cycle<cycles;cycle++){
        for(u s=1;s<=p;s++){
            u min=p;
            /* All multiples of two repetitions use the same cost as the
               drop-last shorter computation, automatically covered. */
            for(u z=0;z<p;z++)m[z]=0;
            for(u x=0;x<p;x++)m[(w[x]-s*x)&mask]++;
            for(u x=0;x<p;x++){
                u val=m[(w[x]-s*x)&mask];
                if(val<min)min=val;
                cost[x]=val;
            }
            if(!cycle) lo+=min;
            double sum=0.;
            for(u x=0;x<p;x++){
                if(cost[x]>min && !type){b[x]=0.;continue;}
                double v=a[x>>1]+a[(x>>1)+(p>>1)];
                if(v==0.){b[x]=0.;continue;}
                if(all){
                    u q=1;int ok=1;
                    for(u k=1;k<h;k++){
                        q*=2;
                        u mod=(w[x]-s*x)&(q-1),r=0,l=q;
                        for(u j=mod;j<p;j+=q)r+=m[j];
                        /* n_j(r)=sum(m)/2^(h-k); test all-depth constraint
                           against precomputed minima stored in stats. */
                        if(r>(p/q)*stats[4+q+(s&(q-1))]){ok=0;break;}
                    }
                    if(!ok){b[x]=0.;continue;}
                }
                if(type){
                    const u diff=(cost[x]-min)*type;
                    v*=diff<63?1./(double)((ll)1<<diff):0.;
                }
                b[x]=v;sum+=v;
            }
            if(!(sum>0))return -(int)s;
            sums[cycle*p+s-1]=sum;
            double inv=1./sum;
            for(u x=0;x<p;x++)a[x]=b[x]*inv;
            if(!cycle)stats[4+p+(s&mask)]=min;
            steps++;
        }
    }
    stats[0]=lo;stats[1]=steps;stats[2]=words;
    return 0;
}
