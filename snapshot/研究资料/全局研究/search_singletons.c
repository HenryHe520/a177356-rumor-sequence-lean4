typedef unsigned long long U;
#define SIZ 1024
static U rng(U *state){
    U y=*state;
    y ^= y<<13; y ^= y>>7; y ^= y<<17;
    return *state=y;
}
/* Quotients of the difference from a chosen word, keeping the first
   r bits; decide uniqueness (kind=0) or absence of the top flip (1).
   An overflow discards this trial only. */
static int check(U s, unsigned r,U x,int kind){
    U L[SIZ],R[SIZ], *p=L,*q=R;
    unsigned n=1;
    p[0]=0;
    for (unsigned j=0;j<r;j++,x>>=1) {
        U d=(x&1)?(U)j-s:s-(U)j;
        unsigned m=0; U mask=(1ULL<<(r-j))-1;
        for(unsigned k=0;k<n;k++){
            U a=p[k],b=a+d;
            if(!(a&1)) q[m++]=(a>>1)&mask;
            if(!(b&1) && (kind|| (d&((mask<<1)|1)))) {
                U h=(b>>1)&mask;
                if(!kind && h==0)return 0;
                q[m++]=h;
            }
            if(m>SIZ-2)return 0;
        }
        U *tmp=p;p=q;q=tmp;n=m;
    }
    if(kind) for(unsigned i=0;i<n;i++) if(p[i]) return 0;
    return 1;
}
U search(U s,unsigned r,int kind,unsigned cap){
    if(!r || r>=63) return ~0ULL;
    U mod=(2ULL<<r)-1, rand=(s+1)^(0xe78fbed6742c1d55ULL+(U)r);
    for(unsigned j=0;j<r;j++){
        U w=((s-j)<<j)&mod;
        if(!kind&&!w&&!j) return ~0ULL;
        if(kind&&w==(1ULL<<r))return ~0ULL;
    }
    for (unsigned i=0;i<cap;i++){
        U x=i?rng(&rand)&(mod>>1):0;
        if(check(s,r,x,kind))return x;
    }
    return ~0ULL;
}
