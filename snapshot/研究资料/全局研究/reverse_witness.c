/* Reverse a block of true ordinary paths, requiring both orientations to stay ordinary.
   No run crossing 2 is permitted. Unsigned state sizes stay below 2^63 by caller checks. */
typedef unsigned long long U;
typedef unsigned int Id;
#define API __declspec(dllexport)
typedef struct { U f; Id next,lo,hi; } Node;
/* Optional high bits are a marker index, unrelated to the state's arithmetic. */
#define LO ((1ULL<<44)-1)
API U parents(U m,Id h, U *src, U cnt, U *dst,U cap,Node *table, Id *head){
    const Id q=1u<<h,mask=q-1;
    for(Id i=0;i<q;i++)head[i]=0;
    table[0]=(Node){0,0,3,3};
    for(Id j=0;j<h;j++){
        Id d=1u<<j;
        for(Id i=0;i<d;i++){
            Node a=table[i];
            table[d+i]=(Node){a.f+((m-j)<<j),0,a.lo,i+1==d?6*d:a.hi};
            if(!i)table[i].lo=6*d;
        }
    }
    for(Id i=0;i<q;i++){
        Id res=(Id)(-table[i].f)&mask;
        table[i].next=head[res];head[res]=i+1;
    }
    U n=0;
    for(U j=0;j<cnt;j++){
        U z=src[j]&LO, tag=src[j]&~LO;
        for(Id i=head[z&mask];i;){
            Node a=table[i-1];i=a.next;
            if(z<a.lo||m+2-z<a.hi)continue;
            if(n>=cap)return cap+1;
            dst[n++]=tag|((z+a.f)>>h);
        }
    }
    return n;
}
