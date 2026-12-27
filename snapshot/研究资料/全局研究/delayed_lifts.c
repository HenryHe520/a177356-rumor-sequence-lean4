/* Mod B^h lifts, h even. D=(M-1)/B modulo B^h.
   All four higher lifts must be shared across both children. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
typedef uint32_t I;
static inline U mx(U x,U y){return x>y?x:y;}
static inline I at(I x,I y,I h,I m){return (x&m)|((y&m)<<h);}

API int lift_bound(I h,I a,I b,I limit,U *mem,U *bounds) {
    I n=1u<<h,m=n-1,sz=n*n;
    U *f=mem,*g=mem+sz;
    for(I i=0;i<sz;++i){f[i]=1;g[i]=0;}
    I t=(h-1)*(n>>2);
    U cap=1ull<<60;
    for(I it=1;it<=limit;++it){
        U best=0;
        /* q along the rectangle [0,n/2) x [0,n/2) represents B^(h-1). */
        for(I y=0;y<n/2;++y)for(I x=0;x<n/2;++x){
            I c=2*y+x;
            U p=0,q=0,r=0;
            for(I j=0;j<4;++j){
                I u=x+j*(n>>1),v=y+j*t;
                U lo=f[at(u,v,h,m)],hi=f[at(u+a,v+b,h,m)];
                p=mx(p,lo);
                q=mx(q,hi);
                r=mx(r,lo+hi);
            }
            g[at(2*x+1,c,h,m)]=p;
            g[at(2*x-1,c,h,m)]=q;
            g[at(2*x,c,h,m)]=(r>cap?cap:r);
            best=mx(best,r);
        }
        /* When g is the initial f, zero the previously unassigned cells. */
        if(it==2)for(I i=0;i<sz;++i)
            if(((i-2*(i>>h))&3)==2)g[i]=0;
        U *z=f;f=g;g=z;
        if(it%5==0){
            bounds[it/5-1]=best;
            if(best<(1ull<<(it/5*3)))return (int)it;
        }
    }
    return 0;
}

/* For h<=s : transfer one row of h input indicators to the delayed row.
   Compute the best sum over subcubes by a zeta transform within each C. */
API void transfer_build(I h,I a,I b,I *table) {
    I n=1u<<h;
    I p=1;
    for(I i=0;i<h;++i)p*=3;
    for(I u=0;u<n*n*n;++u)table[u]=0;
    for(I u=0;u<n;++u){
        I x=0,y=0;
        for(I i=h;i--;){
            y=2*y+x;
            x=2*x+((u>>i)&1);
        }
        for(I c=0;c<p;++c){
            I j=c,t=0,r=0,z=0;
            for(I i=h;i--;){
                I e=j%3;j/=3;
                r=2*r+t;
                t=2*t+(e-1);
                z=2*z+(e!=1);
            }
            I f=t-a*x,g=r-b*x-a*y,idx=0;
            for(I i=0;i<h;++i){
                I d=(f-2*g)&3;
                idx+=d<<(2*i);
                f=(f-d)>>1;
                g=(g-f)>>1;
            }
            table[idx*n+u]=z+1;
        }
    }
}
API void transfer_weight(I h,const I *t,const U *w,U *out) {
    I n=1u<<h;
    U local[512];
    for(I j=0;j<n;++j)out[j]=0;
    for(I idx=0;idx<n*n;++idx){
        for(I j=0;j<n;++j)local[j]=w[t[idx*n+j]];
        for(I p=1;p<n;p*=2)for(I j=0;j<n;j+=p*2)
            for(I i=0;i<p;++i)local[j+p+i]+=local[j+i];
        for(I j=0;j<n;++j)out[j]=mx(out[j],local[(n-1)^j]);
    }
}

/* Exact coefficients, with shared unknown high bits of the fractional parts.
   States are floor(P),floor(A), 0<=P,A<m+n. */
API int fw_bound(I m,I n,I limit,U *mem,U *bounds) {
    I s=m+n,w=s+4;
    U *f=mem+2*w+2,*g=f+w*w;
    for(I j=0;j<2*w*w;++j)mem[j]=0;
    for(I i=0;i<s;++i)for(I j=0;j<s;++j)f[i*w+j]=1;
    U cap=1ull<<60;
    for(I it=1;it<=limit;++it){
        U best=0;
        for(I j=0;j<s;j++){
            for(I i=0;i<s;++i){
                int r=(int)(2*i)-(int)j;
                U b=0;
                if(r>=-1 && r<=(int)s){
                    U *v=f+r*(int)w;
                    for(int d=-1;d<=1;d++){
                        U *p=v+d*(int)w;
                        U a=0,c=0;
                        for(I k=0;k<4;++k){
                            I l=2*j-((k&1)?m:0)-((k&2)?n:0);
                            if(l<s)a+=p[l];
                            if(l+1<s)c+=p[l+1];
                        }
                        b=mx(b,mx(a,c));
                    }
                    b=b>cap?cap:b;
                }
                best=mx(best,b);
                g[i*w+j]=b;
            }
        }
        U *v=f;f=g;g=v;
        if(it%5==0){
            bounds[it/5-1]=best;
            if(best<=(1ull<<(it/5*3)))return (int)it;
        }
    }
    return 0;
}
