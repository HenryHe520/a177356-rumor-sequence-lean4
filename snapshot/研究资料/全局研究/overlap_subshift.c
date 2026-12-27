typedef unsigned int U;
typedef unsigned long long Q;
static Q discounted(Q x, U bits) {
    if(!bits || !x) return x;
    return 1 + ((x-1) >> (bits<63 ? bits:63));
}
static Q mul_upper(Q x,Q y) {
    return (Q)((((unsigned __int128)x*y)+4294967295ull)>>32);
}
/* Each state is a suffix of length h-1. Complementation preserves all costs.
   Only store the smaller state of a complementary pair. Vertices of the next
   step have incoming edges x and x+M. */
__declspec(dllexport) void bound(U h, U *w, U *freq, Q *p, Q *q, Q *res, U *allow, Q *weight) {
    U n=1u<<h, M=n/2, L=M/2;
    Q sum=0, sh=0, stop=0;
    for(U i=0;i<n;i++) freq[i]=0;
    w[0]=0;
    for(U i=0;i<h;i++) for(U j=0;j<(1u<<i);j++) w[j+(1u<<i)] = w[j]+(i<<i);
    for(U i=0;i<L;i++) p[i]=1ull<<45;
    for(U t=0;t<n;t++) {
        for(U i=0;i<n;i++) freq[i]=0;
        for(U i=0;i<n;i++) freq[(t*i-w[i])&(n-1)]++;
        U mn=n;
        for(U i=0;i<n;i++) if(freq[i] && freq[i]<mn)mn=freq[i];
        sum+=mn;
        Q largest=0;
        for(U i=0;i<L;i++) {
            if(!allow[i] && !allow[i+M]){q[i]=0; continue;}
            U a=freq[(t*i-w[i])&(n-1)]-mn;
            U b=freq[(t*(i+M)-w[i+M])&(n-1)]-mn;
            Q val=(allow[i]?mul_upper(p[i>>1],weight[a]):0)+(allow[i+M]?mul_upper(p[L-1-(i>>1)],weight[b]):0);
            q[i]=val; if(val>largest)largest=val;
        }
        Q *r=q; q=p; p=r;
        if(largest>=(1ull<<60)){
            for(U i=0;i<L;i++) p[i]=discounted(p[i],16);
            sh+=16;
        }
        if(largest<(1ull<<15)){
            for(U i=0;i<L;i++) p[i]<<=16;
            stop+=16;
        }
    }
    Q mx=0;
    for(U i=0;i<L;i++)if(p[i]>mx)mx=p[i];
    res[1]=sum; res[2]=sh; res[3]=stop; res[4]=mx;
}
