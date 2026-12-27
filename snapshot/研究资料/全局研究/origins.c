/* Propagate the earliest allowed starting layer for every real state,
   including upper-boundary initial values. */
typedef unsigned int word;
void origins(word N,word H,word k,const word *ys,word *a,word *b,word *z,word *out) {
    word top=2*N+H, inf=top+1;
    a[0]=inf;
    for(word m=1;m<top;m++) {
        b[0]=inf;
        for(word x=1;x<=m;x++) b[x]=m;
        for(word x=0;x<m;x++){
            word v=x+x;
            if(v>=m)v-=m;
            if(a[x]<b[v])b[v]=a[x];
        }
        if(m>=N){
            word first=(m>N+H)?m-H:N;
            word stop=m+1>2*N?2*N:m+1;
            for(word i=first;i<stop;i++){
                word j=m-i;
                for(word r=0;r<k;r++){
                    word idx=(i-N)*k+r;
                    word val;
                    if(!j) val=ys[r];
                    else {
                        val=2*z[idx];
                        if(val>=m)val-=m;
                    }
                    z[idx]=val;
                    out[(idx*(H+1))+j]=i-b[val];
                }
            }
        }
        word *tmp=a;a=b;b=tmp;
    }
}
