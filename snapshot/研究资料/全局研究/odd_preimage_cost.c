/* Enumerate the low-bit states of every two consecutive quotient bits.
   Residues at even layers are halved, mod M=2^h. */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint32_t I;
static inline I smaller(I a,I b){return a<b?a:b;}
static inline void improve(I *p,I x,I n){p[x]=smaller(p[x],n);}
static inline I powlow(I x){return x&(-x);}
API I min_good(I h,I rounds,I *a,I *b,I *w,uint8_t *ok,I *result){
    if(h>17||h<2||(h&1)||rounds>32)return 0;
    I M=1U<<h, mask=M-1, span=M>>2, inf=100000000U, last=0;
    for(I x=0;x<M;x++){
        I s=0;
        for(I j=1;j<h;j++)s+=j*(x&(1U<<j));
        w[x]=s>>1;
        a[x]=0;
    }
    for(I round=0;round<rounds;round++){
        for(I t=1;t<=M;t++){
            /* Actual endpoints have e/2=t mod M. */
            for(I x=0;x<M;x++){ok[x]=0;b[x]=inf;}
            for(I x=0;x<M;x++){
                I y=((M>>1)-t*x+w[x])&mask;
                ok[y]=1;
            }
            /* Only endpoints 2^j and e+2-2^j may have come from a center.
               At the former endpoint skip words with v2(x)=j.
               Complement both the word and endpoint for the other case. */
            for(I j=1;j<h;j++){
                I y=1U<<(j-1);
                if(!ok[y])continue;
                I pass=0,reached=0;
                /* For such y a solution needs 2^v2(x) to divide 2*y.
                   Enumerating the preimages here directly avoids an extra table scan. */
                I stack[20],bits[20],level[20];
                I pos=0;
                stack[pos]=2*y;bits[pos]=0;level[pos++]=0;
                while(pos){
                    --pos;
                    I z=stack[pos],x=bits[pos],k=level[pos];
                    if(k==h){
                        if(powlow(x)!=2*y){reached=1;if(z&1){pass=1;break;}}
                        continue;
                    }
                    I layer=(M<<4)+(t<<1)-k;
                    for(I c=0;c<2;c++){
                        I parent=z+c*layer;
                        if(parent&1)continue;
                        stack[pos]=parent>>1;bits[pos]=x+(c<<k);level[pos++]=k+1;
                    }
                }
                if(reached&&!pass){
                    ok[y]=0;
                    ok[(t+1-y)&mask]=0;
                }
            }
            for(I x=0;x<span;x++){
                I cost=smaller(smaller(a[x],a[x+span]),smaller(a[x+2*span],a[x+3*span]));
                if(cost==inf)continue;
                I q=x<<2;
                improve(b,q,cost);
                improve(b,(q-t)&mask,cost);
                improve(b,(q+1-2*t)&mask,cost);
                improve(b,(q+1-3*t)&mask,cost);
            }
            last=inf;
            for(I y=0;y<M;y++){
                a[y]=b[y]+((b[y]<inf)&ok[y]);
                last=smaller(last,a[y]);
            }
        }
        result[round]=last;
    }
    return last;
}
