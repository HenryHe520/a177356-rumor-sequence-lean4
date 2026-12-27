/* Fold the decreasing-modulus recurrence, one pair per item. */
typedef unsigned int U;
typedef unsigned long long V;
typedef struct { U d,w; } Item;
#define API __declspec(dllexport)
API U drop(U h,U start,Item *a){
    U n=(h-3)>>1;
    for(U j=start;j<n;j++){a[j].d=j+1;a[j].w=1;}
    return n;
}
/* stats: current distinct size, edge mass, centre mass, min edge layer,
   min centre layer, edge visits, centre visits, work, last layer, d_a, d_b */
API int down(U s,U lo,Item *a,Item *b,V *stats,U *trace,U traceN){
    U n=stats[0];
    while(n && s>lo){
        U c=s-3,x=0,y=n,m=0;
        stats[7]+=n;
        while(x<y){
            U da=2*a[x].d,db=c-2*a[y-1].d;
            U d,w;
            if(da<db){d=da;w=a[x].w;x++;}
            else if(da>db){d=db;w=a[y-1].w;--y;}
            else {
                d=da;w=a[x].w;
                if(x+1<y)w+=a[y-1].w;
                x++;--y;
            }
            if(d && 2*d<c){
                b[m].d=d;b[m++].w=w;
            }else{
                U f=d?2:1;
                if(2*d>c)return -1;
                stats[f]+=w;
                stats[f+2]=s-1;
                stats[f+4]++;
                stats[f+8]=d?(c>>2):(c>>1);
                if(traceN==0xffffffffu){
                    U k=trace[0];
                    if(k>=65536)return -2;
                    trace[3*k+1]=s-1;trace[3*k+2]=f;trace[3*k+3]=w;
                    trace[0]=k+1;
                }else if(s<=traceN)trace[(s-1)*2+f-1]=w;
            }
        }
        s--; n=m;
        Item *tmp=a;a=b;b=tmp;
    }
    stats[0]=n;stats[8]=s;
    return 1;
}
