/* Cross-check without complementation. Rebuild the columns by adding each
   new bit weight from the end toward the beginning, then push both edges. */
typedef unsigned long long large;
typedef unsigned small;
__declspec(dllexport) void cross(small h,small *image,small *f,large *vec,
                                large *out,small *legal,large *mult,large *res){
    small n=1u<<h, half=n/2;
    large S=0,R=0;
    for(small j=0;j<half;j++) vec[j]=1ull<<45;
    for(small t=0;t<n;t++){
        image[0]=0;
        for(small k=0;k<h;k++)
            for(small j=0;j<(1u<<k);j++)
                image[(1u<<k)+j]=(image[j]+((t-k)<<k))&(n-1);
        for(small j=0;j<n;j++) f[j]=0;
        for(small j=0;j<n;j++) f[image[j]]++;
        small best=n;
        for(small j=0;j<n;j++) if(f[image[j]]<best)best=f[image[j]];
        S+=best;
        for(small j=0;j<half;j++) out[j]=0;
        for(small j=0;j<n;j++) if(legal[j]&&vec[j/2]){
            unsigned __int128 product=(unsigned __int128)vec[j/2]*mult[f[image[j]]-best];
            if(product)out[j%half]+=(large)((product-1)>>48)+1;
        }
        large high=0;
        for(small j=0;j<half;j++) if(out[j]>high)high=out[j];
        small shift=high>=(1ull<<60)?16:0;
        R+=shift;
        for(small j=0;j<half;j++) vec[j]=(out[j]+((1ull<<shift)-1))>>shift;
    }
    large high=0;
    for(small j=0;j<half;j++) if(vec[j]>high)high=vec[j];
    res[0]=S;res[1]=R;res[2]=high;
}
