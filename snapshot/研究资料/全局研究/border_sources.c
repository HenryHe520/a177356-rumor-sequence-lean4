/* Exact complement histories. Empty boundary histories stay empty.
   At precision i each even x < 2^i with W(x)-marker divisible by
   2^i is stored once; W is strictly increasing on even arguments.
   Cover all odd x by toggling bit 0 in the last check only. */
#define LIMIT 8192
#define MOD 512
typedef struct {int j,x,edge;} State;
typedef struct {int h,u,next;} Record;
static int head[LIMIT+1],f[MOD],G[MOD],tau[9][MOD];
static Record records[50000];
static State p[LIMIT+4],q[LIMIT+4],a[LIMIT+4],c[LIMIT+4];

static int step(const State *A,int L,State *B,int i,int building,int *live) {
    int n=0,seen=0;
    for(int z=0;z<L;z++){
        int j=A[z].j,x=A[z].x,r=A[z].edge;
        if(!(j%2)){
            B[n++]=(State){j/2,x,r};
            seen|=r;
        }
        if(!((j+i)%2)){
            int k=building?0:r;
            B[n++]=(State){(j+i)/2,x|(i<9?(1<<i):0),k};
            seen|=k;
        }
    }
    *live=seen;
    return n;
}
static int high(int b,int d,int extra){
    /* At b >= d+1 the shift from s*2^b vanishes. */
    int mask=(2<<d)-1;
    for(int v=0;v<=mask;v++) f[v]=G[v]=0;
    for(int y=0;y<(1<<d);y++){
        int u=(b*y+tau[d][y])&mask;
        f[u]++;
        if(y&((1<<extra)-1)) G[u]++;
    }
    return mask;
}
static int count(const State *A,int L,int u,int d,int mask,int adjust){
    int m=0,n=1<<d;
    for(int z=0;z<L;z++){
        int v=(u*A[z].x-A[z].j+adjust)&mask;
        int w=(v+u)&mask;
        const int *F=A[z].edge?G:f;
        if(F[v] || f[w])return 0;
        m+=F[v^n]+f[w^n];
    }
    return m;
}
static int report(const State *A,int L,int b,int k,int R,int *out,int cap){
    int old=-1,mask=0,extra=k>b?k-b:0;
    for(int r=head[b];r;r=records[r].next){
        int h=records[r].h,d=h-b,u=records[r].u;
        if(k>h)continue;
        if(old!=d){
            mask=high(b,d,extra);
            old=d;
        }
        int m=count(A,L,u,d,mask,k>b?(2<<extra):0);
        if(m){
            if(R>=cap)return -1;
            out[3*R]=r-1;out[3*R+1]=k;out[3*R+2]=m;
            R++;
        }
    }
    return R;
}
int check(int limit,int N,const int *rec,int *out,int cap,unsigned long long *stats){
    if(limit>LIMIT || N>=50000)return -1;
    for(int i=0;i<=limit;i++)head[i]=0;
    for(int i=0;i<N;i++){
        int h=rec[3*i], b=rec[3*i+1], u=rec[3*i+2], d=h-b;
        if(h>limit || h<2 || b<d+1 || d<0 || d>8 || u<=0 || !(u&1) || u>=(2<<d))return -2;
        records[i+1]=(Record){h,u,head[b]};
        head[b]=i+1;
    }
    for(int d=0;d<=8;d++)for(int x=0;x<(1<<d);x++){
        tau[d][x]=0;
        for(int j=0;j<d;j++)tau[d][x]+=(x&(1<<j))*j;
    }
    unsigned long long steps=0,checked=0;
    int np=1,R=0,alive;
    State *P=p,*Q=q,*A=a,*B=c,*T;
    p[0]=(State){0,0,1};
    for(int b=1;b<=limit;b++){
        /* P is the zero-marker list for b bits. */
        if(np>b+1)return -3;
        if(head[b]){
            for(int k=b+1+(b&1?0:1);k<=limit && k<=b+8;k+=2){
                R=report(P,np,b,k,R,out,cap);
                if(R<0)return -4;
            }
        }
        if(!(b&1)){
            int k=b,L=np;
            for(int i=0;i<L;i++)A[i]=(State){P[i].j-2,P[i].x,P[i].edge};
            alive=1;
            for(int i=k;i<=limit && alive;i++){
                if(L>i+2)return -5;
                if(head[i]){
                    R=report(A,L,i,k,R,out,cap);
                    if(R<0)return -6;
                    checked++;
                }
                if(i==limit)break;
                steps+=L;
                L=step(A,L,B,i,0,&alive);
                T=A;A=B;B=T;
            }
        }
        if(b==limit)break;
        np=step(P,np,Q,b,1,&alive);
        T=P;P=Q;Q=T;
    }
    stats[0]=steps;stats[1]=checked;
    return R;
}
