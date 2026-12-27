/* Costs for ordinary trajectories staying clear of the two endpoints. */
#include "odd_preimage_cost.c"
API I ordinary_min(I h,I mode,I *a,I *b,I *w,I *p,I *q){
    if(h>16||h<4||(h&1))return 0;
    I M=1U<<h, mask=M-1, span=M>>2, half=M>>1, inf=100000000U,last=0;
    for(I x=0;x<M;x++){
        I s=0;
        for(I j=1;j<h;j++)s+=j*(x&(1U<<j));
        w[x]=s>>1;
        a[x]=0;
    }
    for(I t=1;t<=M;t++){
        for(I i=0;i<M;i++)p[i]=0,b[i]=inf;
        for(I i=0;i<half;i++)q[i]=0;
        for(I x=0;x<half;x++){
            I u=w[x]-t*x;
            ++p[u&mask];++q[u&(half-1)];
        }
        for(I x=half;x<M;x++)++p[(w[x]-t*x)&mask];
        for(I x=0;x<span;x++){
            I cost=smaller(smaller(a[x],a[x+span]),smaller(a[x+2*span],a[x+3*span]));
            if(cost==inf)continue;
            I u=x<<2;
            improve(b,u,cost);
            improve(b,(u-t)&mask,cost);
            improve(b,(u+1-2*t)&mask,cost);
            improve(b,(u+1-3*t)&mask,cost);
        }
        last=inf;
        for(I y=0;y<M;y++){
            I v=y&(half-1),r=p[y^half],s=q[v^span],cost=0;
            if(b[y]!=inf){
                switch(mode){
                    case 0:cost=(r>0);break;
                    case 1:cost=(r>0)+(s>0);break;
                    case 2:cost=r+p[y]+s+q[v];break;
                    case 3:cost=r;break;
                    case 4:cost=(r>=2);break;
                    case 5:cost=(r>=4);break;
                    case 6:cost=r+s;break;
                }
            }
            a[y]=b[y]+cost;
            last=smaller(last,a[y]);
        }
    }
    return last;
}
