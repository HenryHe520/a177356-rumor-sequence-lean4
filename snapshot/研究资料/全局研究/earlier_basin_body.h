void CAT(Hbits)(u32 k,u32 samples,u32 columns,const u64* layers,const u64* starts,
        u32 limit,u32* counts,u32* merged){
    typedef unsigned _BitInt(3*Hbits+64) big;
    const u32 width=(3*Hbits+63)/64+1;
    if(k>Hbits||columns>16||limit>8192)return;
    big a[8192];
    for(u32 n=0;n<samples;n++) {
        big m=0,end[16];
        for(u32 l=0;l<width;l++)
            m|=(big)layers[n*width+l]<<(64*l);
        for(u32 c=0;c<columns;c++){
            big v=0;
            for(u32 l=0;l<width;l++)
                v|=(big)starts[c*width+l]<<(64*l);
            big y=v;
            for(u32 i=1;i<=k;i++){
                v<<=1;
                if(v>=m+i)v-=m+i;
            }
            end[c]=v;
            for(u32 e=0;e<c;e++)merged[e*columns+c]+=(v==end[e]);
            u32 len=1;
            a[0]=v;
            for(u32 i=2*k;i>0;i--){
                big s=m+i-k;
                if(i==k){
                    // Remove exactly those paths already at y on layer m.
                    u32 q=0;
                    for(u32 t=0;t<len;t++)if(a[t]!=y)a[q++]=a[t];
                    len=q;
                }
                if(!len)break;
                if((s&1)!=0){
                    u32 q=0;
                    for(u32 t=0;t<len;t++){
                        big x=a[t];
                        x=(x+((x&1)?s:0))>>1;
                        if(x+1<s)a[q++]=x;
                    }
                    len=q;
                }else{
                    u32 q=0;
                    for(u32 t=0;t<len;t++)if((a[t]&1)==0)a[q++]=a[t]>>1;
                    len=q;
                    if(2*q>limit){counts[n*columns+c]=~(u32)0;return;}
                    for(u32 t=0;t<q;t++){
                        big x=a[t]+(s>>1);
                        if(x+1<s)a[len++]=x;
                    }
                }
            }
            counts[n*columns+c]=len;
        }
    }
}
