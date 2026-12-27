/* Propagate all legal seeds from start through end, stopping at cohort extinction.
   Precondition end < 2^62. On a hit, count only units in [lo,end]. */
typedef unsigned long long U;
__declspec(dllexport) U sweep(U start,U lo,U end,U *v,U *seen,U *hits,U *n,U cap) {
    U len=start;
    *n=0;
    for(U i=0;i<len;++i) v[i]=i+1;
    for(U m=start+1;m<=end;++m) {
        U k=0;
        for(U i=0;i<len;++i) {
            U a=v[i]+v[i];
            if(a>=m) a-=m;
            if(!a) continue;
            if(a==1 && m>=lo && (*n==0 || hits[*n-1]!=m)) {
                if(*n==cap) return 0;
                hits[(*n)++]=m;
            }
            if(m<=2*start) {
                if(seen[a]==m) continue;
                seen[a]=m;
            }
            v[k++]=a;
        }
        len=k;
        if(!len) return m;
    }
    return end+1;
}
