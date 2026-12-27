/* Independent census. A state stores the maximum mirror count among
   all live first-return trajectories with the same residue, plus one. */
typedef unsigned int U;
__declspec(dllexport) U maxima(U n,U *key,U *value,U *best) {
    U size=0, peak=0;
    for (U m=28;m<=n;++m) {
        U k=0;
        for(U i=0;i<size;i++) {
            U z=key[2*i]*2, v=key[2*i+1];
            if(z>=m) z-=m;
            if(!z)continue;
            if(z==1) {
                if(v>best[m])best[m]=v;
                continue;
            }
            if(z==2)++v;
            if(!value[z])key[2*k++]=z;
            if(v>value[z])value[z]=v;
        }
        if(m%16==12 || ! (m%16)) {
            if(!value[2]){key[2*k++]=2;value[2]=1;}
        }
        for(U i=0;i<k;i++){
            U z=key[2*i];
            key[2*i+1]=value[z];
            value[z]=0;
        }
        if(k>peak)peak=k;
        size=k;
    }
    return peak;
}
