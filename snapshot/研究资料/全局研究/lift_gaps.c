/* Backward test of all lift classes at once. Each completed branch
   is a new word first differing at this endpoint. Only low Q bits
   are needed before the first division. */
typedef unsigned _BitInt(256) U;
typedef unsigned long long W;
typedef struct { U c; int j; } Frame;
static W next64(W *seed) {
    W x=(*seed+=0x9e3779b97f4a7c15ULL);
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
static U draw(W *seed) {
    U x=0;
    for(int i=0;i<4;i++)x=(x<<64)|next64(seed);
    return x;
}
static W start(U t,int g) {
    W a=1; int n=1<<g;
    for(int i=0;i<g;i++){
        int u=(int)(((W)t-i)<<i)&(n-1);
        if(u)a|=(a<<u)|(a>>(n-u));
        if(n<64)a&=(1ULL<<n)-1;
    }
    return a;
}
static W step(U t,U x,int h,int g,W base,W alive,W *mass) {
    U s=t+h;
    if(s&1)return alive;
    int n=1<<g;
    Frame stack[260];
    int top=1;
    stack[0]=(Frame){((x&1)?-s:s)>>1,1};
    while(top){
        Frame f=stack[--top];
        U c=f.c;
        int i=f.j;
        for(;i<h;i++){
            U v=s-i;
            if((x>>i)&1)c-=v;
            if(v&1){if(c&1)c+=v;}
            else{
                if(c&1)break;
                stack[top++]=(Frame){(c+v)>>1,i+1};
            }
            c>>=1;
        }
        if(i==h){
            int u=(int)((W)c&(n-1));
            (*mass)++;
            alive&=~(u?((base<<u)|(base>>(n-u))):base);
            if(!alive)break;
        }
    }
    return alive;
}
__declspec(dllexport)
int branch(W t,W x,int h,int g,W *mass,W *a) {
    if(g<1||g>5||h<1||h>55)return -1;
    W base=start(t,g), alive=((1ULL<<(1<<g))-1)^base;
    *mass=1;
    for(int j=1;j<=h&&alive;j++)alive=step(t,x>>(h-j),j,g,base,alive,mass);
    *a=alive;
    return 0;
}
__declspec(dllexport)
int sample(int h,int g,W count,W seed,W *a,double *d,W *updates,W *seen) {
    if(g<1||g>6||h<1||h+g>256)return -1;
    int n=1<<g;
    for(W k=0;k<count;k++){
        U t=draw(&seed),bits=draw(&seed),x=0;
        W base=start(t,g),alive=(n==64?~0ULL:((1ULL<<n)-1))^base;
        W mass=1;
        int last=0;
        for(int j=1;j<=h&&alive;j++){
            x=(x<<1)|(bits&1); bits>>=1;
            W old=mass;
            alive=step(t,x,j,g,base,alive,&mass);
            if(!alive)break;
            if(old!=mass)last=j;
            if(j==h||(j&(j-1))==0||j==12||j==24||j==48||j==96){
                for(int y=0;y<n;y++)if((alive>>y)&1){
                    a[j*n+y]++;
                    d[j]+=1.0/mass;
                    if(last*2>j)updates[j]++;
                    if(mass>seen[j])seen[j]=mass;
                }
            }
        }
    }
    return 0;
}
