/* Exact walks and folded entrances near a power of two.
   Convention row zero denotes all starting points before the first step. */
typedef unsigned long long U;
typedef long long I;
static U draw(U *s) {
    U x=*s;
    x^=x<<13;
    x^=x>>7;
    x^=x<<17;
    return *s=x;
}
static U smallest(U a, U b) {return a<b?a:b;}
void at_layer(unsigned n,U S,U M,unsigned B,U size,int random,U seed,
                U *bins,U *cross) {
    const U R=M/n;
    const U thresholds[4]={M/(4*n),M/(2*n),R,2*M/n};
    for(U k=0;k<size;k++) {
        U z=random?draw(&seed)%S+1:k+1, m=S;
        U d=smallest(z,m+2-z);
        unsigned hits=0,low=0,high=0,visits=0,mask=0;
        for(unsigned r=0;r<B;r++) {
            unsigned before=hits;
            for(unsigned j=0;j<n;j++) {
                ++m;
                U x=z+z;
                unsigned b=x>m;
                z=x-(b?m:0);
                U v=m+2-z;
                unsigned l=(b&&z<=R),h=(!b&&v<=R);
                hits+=l+h;
                low+=l;
                high+=h;
                visits+=(z<=R||v<=R);
                d=smallest(d,smallest(z,v));
            }
            mask|=(hits>before)<<r;
            U *u=bins+16*r;
            for(int t=0;t<4;t++)u[t]+=(d>thresholds[t]);
            u[4]+=hits;u[5]+=low;u[6]+=high;u[7]+=visits;
            u[8]+=hits*(hits-1);
            u[9]+=low*high;
            u[10+(hits>5?5:hits)]++;
        }
        cross[mask]++;
    }
}
void experiment(unsigned n,I a,unsigned B,U size,int random,U seed,
                U *bins,U *cross) {
    const U M=(U)1<<n;
    at_layer(n,M+a,M,B,size,random,seed,bins,cross);
}
