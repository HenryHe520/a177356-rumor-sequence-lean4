/* Keep the smallest unit seed at each live state. Every discarded
   representative receives a strictly smaller parent and a live witness.
   Unsigned 32-bit shifts retain the last 32 greedy bits. */
#include <stdint.h>
typedef uint32_t U;
typedef struct { U z, seed, code; } Group;
typedef struct { U parent, at, value, end, code; } Row;
__declspec(dllexport) U scan(U n,U stop,Group *g,U *slot,Row *r){
    U size=0,peak=0;
    for(U m=5;m<=stop;m++){
        U k=0;
        U launch=m<=n && (m&1);
        for(U i=0;i<size+launch;i++){
            Group a;
            if(i==size) a=(Group){1,m,0};
            else {
                a=g[i];
                U b=(2*a.z>=m);
                a.z=2*a.z-b*m;
                a.code=2*a.code+b;
                if(!a.z){
                    r[a.seed]=(Row){0,0,0,m,a.code};
                    continue;
                }
            }
            if(slot[a.z]){
                Group *p=g+slot[a.z]-1;
                if(p->seed>a.seed){ Group tmp=*p; *p=a; a=tmp; }
                r[a.seed]=(Row){p->seed,m,a.z,0,a.code};
            }else{
                g[k]=a;
                slot[a.z]=++k;
            }
        }
        for(U i=0;i<k;i++)slot[g[i].z]=0;
        if(k>peak)peak=k;
        size=k;
    }
    for(U u=5;u<=n;u+=2){
        Row *p=r+u;
        if(!p->parent)continue;
        Row *q=r+p->parent;
        if(!q->end)continue;
        p->end=q->end;
        U h=p->end-p->at;
        if(h>=32)p->code=q->code;
        else p->code=(p->code<<h)|(q->code%((U)1<<h));
    }
    return peak;
}

/* For roots still live at 'stop', do not execute the last eight steps.
   Record the first exact eight-bit test; if two roots meet, reuse the
   same future test. Earlier positive states are checked by recurrence. */
typedef uint64_t W;
__declspec(dllexport) U extend(U n,U stop,U limit,Row *r,W *moment,W *result,U cap){
    U count=0;
    for(U u=5;u<=n;u+=2){
        if(r[u].parent || r[u].end)continue;
        if(count==cap)return 1;
        W *a=result+6*count++;
        a[0]=u;
        W y=1;
        for(W m=u+1;m<=stop;m++){
            y*=2;
            if(y>=m)y-=m;
            if(!y)return 2;
        }
        a[1]=y; a[2]=y;
    }
    U live=count;
    for(W b=stop;live && b<=limit;b++){
        for(U i=0;i<count;i++){
            W *a=result+6*i;
            if(a[3])continue;
            W y=a[2],m=b+8,c=(256*y+m-1)/m;
            if(c<256 && (c&1) && m*c==256*y+moment[c]){
                a[3]=b; a[4]=c; live--;
                continue;
            }
            for(U j=0;j<i;j++){
                W *prev=result+6*j;
                if(!prev[3] && prev[2]==y){
                    a[3]=b; a[5]=j+1; live--; break;
                }
            }
        }
        for(U i=0;i<count;i++){
            W *a=result+6*i;
            if(a[3])continue;
            a[2]*=2;
            if(a[2]>=b+1)a[2]-=b+1;
            if(!a[2])return 3;
        }
    }
    return live?4:0;
}
