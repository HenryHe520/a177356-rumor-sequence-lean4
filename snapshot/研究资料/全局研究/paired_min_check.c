/* A second implementation, from initial layers. Counts all complete words,
   stores the cheaper of two predecessors at each state. No complement reduction
   needed on the subset sums, but the DP stores one orientation per pair. */
typedef unsigned u32;
typedef unsigned short u16;
__declspec(dllexport)
void new_min(u32 h,u16 *ex,u32 *img,u32 *freq,u32 *mins){
    u32 n=1u<<h;
    for(u32 s=0;s<n;s++){
        img[0]=0;
        for(u32 j=0;j<h;j++)
            for(int i=(1<<j)-1;i>=0;i--){
                img[2*i+1]=(2*img[i]+s+j+1)%n;
                img[2*i]=2*img[i]%n;
            }
        for(u32 a=0;a<n;a++)freq[a]=0;
        for(u32 a=0;a<n;a++)freq[img[a]]++;
        u32 b=n;
        for(u32 a=0;a<n;a++)
            if(freq[img[a]]<b)b=freq[img[a]];
        mins[(s+h)%n]=b;
        for(u32 a=0;a<n/2;a++)
            ex[((s+h)%n)*(n/2)+a]=freq[img[a]]-b;
    }
}
__declspec(dllexport)
void path_min(u32 h,u32 r,u32 l,u16 *ex,u32 *dp,u32 *out,u32 *res) {
    u32 b=1u<<(h-1), n=b+b, k=b/2;
    for(u32 j=0;j<k;j++)dp[j]=0;
    for(u32 i=0;i<l;i++){
        u16 *u=ex+(i%n)*b,*v=ex+((i+r)%n)*b;
        for(u32 j=0;j<k;j++){
            u32 p=j,q=b-1-j;
            u32 x=dp[p>>1]+u[p]+v[p];
            u32 y=dp[q>>1]+u[q]+v[q];
            out[j]=x<y?x:y;
        }
        u32 *tmp=dp;dp=out;out=tmp;
    }
    u32 best=~0u;
    for(u32 j=0;j<k;j++)if(dp[j]<best)best=dp[j];
    *res=best;
}
