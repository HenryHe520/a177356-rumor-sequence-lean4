/* Independent unsorted merge. Record the time and direction of every
   new small contact for each eligible seed. No restarts or intermediate cut. */
typedef unsigned int U;
typedef struct {U z,first,last;} Group;
__declspec(dllexport) U histories(U n,U end,U cap,Group *a,U *slots,U *link,U *hist,U *len,U *finish) {
    U size=0,starts=0;
    for(U m=28;m<=end;m++){
        U k=0;
        for(U i=0;i<size;i++){
            Group g=a[i];
            U z=g.z*2;
            if(z>=m)z-=m;
            if(z<=1 || (z==2 && g.z!=1)){
                for(U j=g.first;j;j=link[j]){
                    if(len[j]>=cap)return 1;
                    hist[j*cap+len[j]++]=4*m+z;
                }
            }
            if(!z)continue;
            if(slots[z]){
                Group *b=a+slots[z]-1;
                link[b->last]=g.first;b->last=g.last;
            }else{
                g.z=z;a[k]=g;slots[z]=++k;
            }
        }
        if(m<=n && (m%16==0 || m%16==12)){
            U j=++starts;
            if(slots[2]){
                Group *b=a+slots[2]-1;
                link[b->last]=j;b->last=j;
            }else{
                a[k]=(Group){2,j,j};slots[2]=++k;
            }
        }
        for(U i=0;i<k;i++)slots[a[i].z]=0;
        size=k;
    }
    if(starts!=n/8-2)return 2;
    for(U i=0;i<size;i++)
        for(U j=a[i].first;j;j=link[j])finish[j]=a[i].z;
    return 0;
}
