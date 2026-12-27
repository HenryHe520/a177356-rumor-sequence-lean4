/* Independent direct-word verifier. No complementary word or forward
   carry list. Solve for the most significant bit by a greedy inequality.
   A code is even x mod 512 plus 512 if the low k bits of x+1 are all
   ones. -1 means no representation. */
#define MAXH 8192
#define LOW 511
#define TAG 512
typedef unsigned long long count_t;
static int Z[MAXH+4],W[MAXH+4],D[MAXH+4],E[MAXH+4],next[50000],start[MAXH+1];
static int cur[512],off[512],nxt[512];
static int power(int i){return (i<9?1<<i:0);}
static int bitcost(int y){
    int a=0;
    for(int i=0;y;i++,y>>=1)if(y%2)a+=i<<i;
    return a;
}
static int *X;
static int value(int h,int b,int u,int k,int j0,int j1,int adj){
    int d=h-b,mod=1<<d;
    int extra=k>b?k-b:0, mask=(1<<extra)-1,odd=0;
    for(int j=j0;j<=j1;j++){
        if(X[j]<0)continue;
        int code=X[j]&LOW;
        int tail=(X[j]&TAG)!=0;
        if(k==b-1)tail=(j==b-2 || j==(b-3)/2);
        /* x is always even. Test x and x+1 separately. */
        for(int i=1;i<=2;i++){
            int target=u*(code+i)-j-adj;
            for(int y=cur[target&(mod-1)];y>=0;y=nxt[y]){
                if(i==2 && tail && (y&mask)==mask)continue;
                if(((target-off[y])&mod)==0)return 0;
                odd++;
            }
        }
    }
    return odd;
}
static int test(int b,int k,int j0,int j1,int adj,int *Y){
    int old=-1,n=0;
    for(int r=start[b];r;r=next[r]){
        int h=Y[5*r],u=Y[5*r+2];
        if(h<k)continue;
        int d=h-b;
        if(d!=old){
            int m=1<<d;
            for(int i=0;i<m;i++)cur[i]=-1;
            for(int y=0;y<m;y++){
                off[y]=b*y+bitcost(y);
                int f=off[y]&(m-1);
                nxt[y]=cur[f];cur[f]=y;
            }
            old=d;
        }
        int v=value(h,b,u,k,j0,j1,adj);
        if(v){
            if(Y[5*r+3]!=k || Y[5*r+4]!=v)return -r;
            Y[5*r+4]=-v;
            n++;
        }
    }
    return n;
}
int audit(int H,int R,int *Y,count_t *stats){
    if(H>MAXH || R>=50000)return -100000;
    for(int i=0;i<=H;i++)start[i]=0;
    for(int r=1;r<=R;r++){
        int h=Y[5*r],b=Y[5*r+1];
        if(b<2 || h>H || h<b || h-b>8 || h>=2*b)return -100001;
        next[r]=start[b];start[b]=r;
    }
    int *A=Z,*B=W,*tmp;
    A[0]=2|TAG; /* W(2)=2 */
    int found=0; count_t work=0,candidates=0;
    for(int b=2;b<=H;b++){
        X=A;
        if(start[b])for(int k=b-(b%2);k<=H && k<=b+8;k+=2){
            int z=test(b,k,0,b-2,1<<(k+1-b),Y);
            if(z<0)return z;
            found+=z;
        }
        if((b%2)==1 && b<H){
            int k=b-1,live=0;
            int *P=D,*Q=E;
            for(int j=1;j<=b-1;j++){
                int x=2*j-1, e=x>=b,t=x-e*b;
                P[j]=-1;
                if(t>b-2 || A[t]<0)continue;
                int tag=(t==b-2 || t==(b-3)/2)?TAG:0;
                P[j]=(A[t]&LOW)+e*power(b)+tag;
                live+=tag;
            }
            for(int m=b+1;m<=H && live;m++){
                if(start[m]){
                    X=P;
                    int z=test(m,k,1,m-2,0,Y);
                    if(z<0)return z;
                    found+=z;
                    candidates++;
                }
                if(m==H)break;
                live=0;
                work+=m-1;
                for(int j=1;j<=m-1;j++){
                    int x=2*j,e=x>m,t=x-e*m;
                    int v=t<=m-2?P[t]:-1;
                    Q[j]=v<0?-1:v+e*power(m);
                    if(v>=TAG)live++;
                }
                tmp=P;P=Q;Q=tmp;
            }
        }
        for(int j=0;j<=b-1;j++){
            int x=2*j,e=x>=b,t=x-e*b;
            B[j]=(t>b-2 || A[t]<0)?-1:((A[t]&LOW)+e*power(b)+(j==b-1?TAG:0));
        }
        tmp=A;A=B;B=tmp;
    }
    for(int r=1;r<=R;r++)if(Y[5*r+4]>0)return -r;
    stats[0]=work;stats[1]=candidates;
    return found;
}
